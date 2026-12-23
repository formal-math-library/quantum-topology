/-
Families of spheres, their pieces, and the invariant of a decomposition.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Merge
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Split
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Decompositions by spheres

A decomposition is a finite family of disjoint bicollared spheres every piece of which is trivial
or capped by an irreducible manifold.  It has two invariants: the number of spheres less the
number of pieces plus one, and for each oriented manifold other than the sphere the number of
pieces it caps.  Adding a sphere keeps both, and so does removing a sphere between two pieces of
which one is trivial.

* `KneserMilnor.IsBicollared`, `KneserMilnor.IsSphereFamily`, `KneserMilnor.cut`,
  `KneserMilnor.cutComponents`, `KneserMilnor.IsDecomposition`, `KneserMilnor.IsEquivalent`.
* `KneserMilnor.cutComponents_eq_of_partition`, `KneserMilnor.IsSphereFamily.finite_cutComponents`.
* `KneserMilnor.IsDecomposition.insert`, `KneserMilnor.IsDecomposition.union`,
  `KneserMilnor.IsDecomposition.remove`, `KneserMilnor.IsDecomposition.isEquivalent_of_disjoint`.
-/

open Set Metric Filter Topology TopManifold

noncomputable section

namespace KneserMilnor

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private theorem isConnected_univ_S2 : IsConnected (univ : Set S2) := by
  obtain ⟨x⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine ⟨⟨x, trivial⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

section Families

variable {X : Type*} [TopologicalSpace X]

/-- A set is a bicollared sphere. -/
def IsBicollared (S : Set X) : Prop :=
  ∃ c : S2 × ℝ → X, IsOpenEmbedding c ∧ (range fun x => c (x, 0)) = S

/-- A finite family of disjoint bicollared spheres. -/
structure IsSphereFamily (F : Set (Set X)) : Prop where
  finite : F.Finite
  pairwiseDisjoint : F.PairwiseDisjoint id
  isBicollared : ∀ S ∈ F, IsBicollared S

/-- The space less the spheres of the family. -/
def cut (F : Set (Set X)) : Set X := (⋃₀ F)ᶜ

/-- The components of the space cut along the family. -/
def cutComponents (F : Set (Set X)) : Set (Set X) :=
  {P | ∃ x ∈ cut F, P = connectedComponentIn (cut F) x}

variable {F : Set (Set X)} {S : Set X}

/-- A bicollared sphere is connected. -/
theorem IsBicollared.isConnected (h : IsBicollared S) : IsConnected S := by
  obtain ⟨c, hc, rfl⟩ := h
  have := isConnected_univ_S2.image (fun x => c (x, (0 : ℝ)))
    (hc.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  rwa [image_univ] at this

/-- A bicollared sphere is compact. -/
theorem IsBicollared.isCompact (h : IsBicollared S) : IsCompact S := by
  obtain ⟨c, hc, rfl⟩ := h
  exact isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const))

/-- A sphere in an open set has a collar in it. -/
theorem IsBicollared.exists_collar_subset (h : IsBicollared S) {U : Set X} (hU : IsOpen U)
    (hSU : S ⊆ U) :
    ∃ c : S2 × ℝ → X, IsOpenEmbedding c ∧ (range fun x => c (x, 0)) = S ∧ range c ⊆ U := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨W, V, -, hV, hW, hV0, hWV⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hc.continuous)
    (fun q hq => hSU ⟨q.1, by rw [← show q.2 = 0 from hq.2]⟩)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (hV0 (mem_singleton 0)))
  set B := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have hB : IsOpenEmbedding B :=
    B.isOpenEmbedding (OpenPartialHomeomorph.univBall_source 0 ε)
  refine ⟨fun q => c (q.1, B q.2), hc.comp (IsOpenEmbedding.id.prodMap hB), ?_, ?_⟩
  · simp [B, OpenPartialHomeomorph.univBall_apply_zero]
  · rintro _ ⟨q, rfl⟩
    refine hWV ⟨hW trivial, hεV ?_⟩
    have := B.map_source (show q.2 ∈ B.source by
      rw [OpenPartialHomeomorph.univBall_source]; trivial)
    rwa [OpenPartialHomeomorph.univBall_target 0 hε] at this

variable [T2Space X]

/-- The space cut along a family is open. -/
theorem IsSphereFamily.isOpen_cut (hF : IsSphereFamily F) : IsOpen (cut F) := by
  rw [cut, sUnion_eq_biUnion]
  exact (hF.finite.isClosed_biUnion fun S hS => (hF.isBicollared S hS).isCompact.isClosed)
    |>.isOpen_compl

omit [T2Space X] in
/-- A component is preconnected, nonempty and off the spheres. -/
theorem cutComponents_spec {P : Set X} (hP : P ∈ cutComponents F) :
    IsPreconnected P ∧ P.Nonempty ∧ P ⊆ cut F := by
  obtain ⟨x, hx, rfl⟩ := hP
  exact ⟨isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩,
    connectedComponentIn_subset _ _⟩

omit [T2Space X] in
/-- Different components are disjoint. -/
theorem pairwiseDisjoint_cutComponents : (cutComponents F).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
  refine disjoint_left.2 fun z hzx hzy => hne ?_
  rw [connectedComponentIn_eq hzx, connectedComponentIn_eq hzy]

omit [T2Space X] in
/-- A preconnected set off the spheres that meets a component lies in it. -/
theorem subset_of_mem_cutComponents {P : Set X} (hP : P ∈ cutComponents F) {C : Set X}
    (hC : IsPreconnected C) (hsub : C ⊆ cut F) (hne : (C ∩ P).Nonempty) : C ⊆ P := by
  obtain ⟨x, -, rfl⟩ := hP
  obtain ⟨z, hzC, hzP⟩ := hne
  rw [connectedComponentIn_eq hzP]
  exact hC.subset_connectedComponentIn hzC hsub

omit [T2Space X] in
/-- The components cover the cut space. -/
theorem sUnion_cutComponents : ⋃₀ cutComponents F = cut F :=
  subset_antisymm (sUnion_subset fun _ hP => (cutComponents_spec hP).2.2) fun x hx =>
    ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

omit [T2Space X] in
/-- A partition of the cut space into open nonempty preconnected sets is that into components. -/
theorem cutComponents_eq_of_partition {Rs : Set (Set X)} (ho : ∀ P ∈ Rs, IsOpen P)
    (hc : ∀ P ∈ Rs, IsPreconnected P) (hn : ∀ P ∈ Rs, P.Nonempty) (hd : Rs.PairwiseDisjoint id)
    (hcov : ⋃₀ Rs = cut F) : cutComponents F = Rs := by
  have key : ∀ P ∈ Rs, ∀ x ∈ P, connectedComponentIn (cut F) x = P := by
    intro P hP x hx
    refine subset_antisymm ?_ ((hc P hP).subset_connectedComponentIn hx
      (hcov ▸ subset_sUnion_of_mem hP))
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (ho P hP)
      (isOpen_sUnion fun Q hQ => ho Q hQ.1) (disjoint_sUnion_right.2 fun Q hQ =>
        hd hP hQ.1 (Ne.symm hQ.2)) (fun y hy => ?_)
      ⟨x, mem_connectedComponentIn (hcov ▸ mem_sUnion_of_mem hx hP), hx⟩
      (v := ⋃₀ (Rs \ {P}))
    obtain ⟨Q, hQ, hyQ⟩ := hcov.superset (connectedComponentIn_subset _ _ hy)
    rcases eq_or_ne Q P with rfl | hne
    · exact .inl hyQ
    · exact .inr ⟨Q, ⟨hQ, hne⟩, hyQ⟩
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨Q, hQ, hxQ⟩ := hcov.superset hx
    rwa [key Q hQ x hxQ]
  · intro hP
    obtain ⟨x, hx⟩ := hn P hP
    exact ⟨x, hcov ▸ mem_sUnion_of_mem hx hP, (key P hP x hx).symm⟩

variable [LocallyConnectedSpace X]

/-- Components are open. -/
theorem IsSphereFamily.isOpen_of_mem (hF : IsSphereFamily F) {P : Set X}
    (hP : P ∈ cutComponents F) : IsOpen P := by
  obtain ⟨x, -, rfl⟩ := hP
  exact hF.isOpen_cut.connectedComponentIn

omit [LocallyConnectedSpace X] in
/-- A sphere has a collar that misses the other spheres. -/
theorem IsSphereFamily.exists_collar (hF : IsSphereFamily F) (hS : S ∈ F) :
    ∃ c : S2 × ℝ → X, IsOpenEmbedding c ∧ (range fun x => c (x, 0)) = S ∧
      range c ⊆ cut (F \ {S}) :=
  (hF.isBicollared S hS).exists_collar_subset
    (IsSphereFamily.isOpen_cut ⟨hF.finite.sdiff, hF.pairwiseDisjoint.subset sdiff_subset,
      fun T hT => hF.isBicollared T hT.1⟩)
    fun _ hx ⟨_, hT, hxT⟩ => disjoint_left.1 (hF.pairwiseDisjoint hT.1 hS hT.2) hxT hx

omit [T2Space X] [LocallyConnectedSpace X] in
/-- Off its middle such a collar misses all spheres. -/
theorem collar_mem_cut {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hcS : (range fun x => c (x, 0)) = S) (hcF : range c ⊆ cut (F \ {S})) (x : S2) {t : ℝ}
    (ht : t ≠ 0) : c (x, t) ∈ cut F := by
  rintro ⟨T, hT, hxT⟩
  rcases eq_or_ne T S with rfl | hne
  · obtain ⟨y, hy⟩ := hcS.superset hxT
    exact ht (congrArg Prod.snd (hc.injective hy)).symm
  · exact hcF ⟨(x, t), rfl⟩ ⟨T, ⟨hT, hne⟩, hxT⟩

/-- A family in a connected space has finitely many components. -/
theorem IsSphereFamily.finite_cutComponents [PreconnectedSpace X] (hF : IsSphereFamily F) :
    (cutComponents F).Finite := by
  choose c hc hcS hcF using fun S : F => hF.exists_collar S.2
  obtain ⟨x₀, -⟩ := isConnected_univ_S2.nonempty
  have : Finite F := hF.finite.to_subtype
  refine ((finite_range fun q : F × Bool =>
    connectedComponentIn (cut F) (c q.1 (x₀, if q.2 then 1 else -1))).insert univ).subset fun P hP => ?_
  obtain ⟨hPc, hPn, hPsub⟩ := cutComponents_spec hP
  have hPo := hF.isOpen_of_mem hP
  by_cases hcl : IsClosed P
  · exact .inl ((isClopen_iff.1 ⟨hcl, hPo⟩).resolve_left hPn.ne_empty)
  obtain ⟨y, hy, hyP⟩ : ∃ y ∈ closure P, y ∉ P := not_subset.1 fun h =>
    hcl (closure_subset_iff_isClosed.1 h)
  obtain ⟨S, hS, hyS⟩ : y ∈ ⋃₀ F := by
    by_contra hyF
    obtain ⟨z, hz, hzP⟩ := mem_closure_iff.1 hy _
      (hF.isOpen_cut.connectedComponentIn (x := y)) (mem_connectedComponentIn hyF)
    exact hyP (subset_of_mem_cutComponents hP isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) ⟨z, hz, hzP⟩ (mem_connectedComponentIn hyF))
  obtain ⟨s, hs⟩ := (hcS ⟨S, hS⟩).superset hyS
  obtain ⟨_, ⟨⟨x, t⟩, rfl⟩, hxP⟩ := mem_closure_iff.1 hy _ (hc ⟨S, hS⟩).isOpen_range ⟨_, hs⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact hPsub hxP ⟨S, hS, (hcS ⟨S, hS⟩).subset ⟨x, rfl⟩⟩
  refine .inr ⟨(⟨S, hS⟩, decide (0 < t)), ?_⟩
  have hmem := fun (u : S2) {s : ℝ} (hs : s ≠ 0) =>
    collar_mem_cut (hc ⟨S, hS⟩) (hcS ⟨S, hS⟩) (hcF ⟨S, hS⟩) u hs
  have hside : ∀ T : Set ℝ, IsPreconnected T → (0 : ℝ) ∉ T → t ∈ T →
      c ⟨S, hS⟩ '' univ ×ˢ T ⊆ P := fun T hT h0 htT =>
    subset_of_mem_cutComponents hP ((isConnected_univ_S2.isPreconnected.prod hT).image _
      (hc ⟨S, hS⟩).continuous.continuousOn)
      (by rintro _ ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩; exact hmem u fun h => h0 (h ▸ hv))
      ⟨_, ⟨(x, t), ⟨trivial, htT⟩, rfl⟩, hxP⟩
  obtain ⟨z, hz, rfl⟩ := hP
  rcases ht.lt_or_gt with h | h
  · simp only [decide_eq_false h.not_gt, Bool.false_eq_true, if_false]
    exact (connectedComponentIn_eq (hside (Iio 0) isPreconnected_Iio self_notMem_Iio h
      ⟨(x₀, -1), ⟨trivial, mem_Iio.2 (by norm_num)⟩, rfl⟩)).symm
  · simp only [decide_eq_true h, if_true]
    exact (connectedComponentIn_eq (hside (Ioi 0) isPreconnected_Ioi self_notMem_Ioi h
      ⟨(x₀, 1), ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩)).symm

end Families

section Oriented

variable {M : OrientedManifold.{u} 3}

/-- A piece is trivial or capped by an irreducible manifold. -/
def IsGoodPiece (P : Set M.carrier) : Prop :=
  IsTrivialPiece P ∨
    ∃ Y : OrientedManifold.{u} 3, CapsTo P Y ∧ Manifold3.IsIrreducible Y.carrier

/-- A family of spheres with good pieces. -/
structure IsDecomposition (F : Set (Set M.carrier)) : Prop where
  isSphereFamily : IsSphereFamily F
  isGoodPiece : ∀ P ∈ cutComponents F, IsGoodPiece P

/-- The number of spheres less the number of pieces, plus one. -/
def excess (F : Set (Set M.carrier)) : ℤ := F.ncard - (cutComponents F).ncard + 1

/-- The number of pieces capped by an oriented manifold. -/
def capCount (F : Set (Set M.carrier)) (Y : OrientedManifold.{u} 3) : ℕ :=
  {P ∈ cutComponents F | CapsTo P Y}.ncard

/-- Families with the same invariants. -/
def IsEquivalent (F G : Set (Set M.carrier)) : Prop :=
  excess F = excess G ∧ ∀ Y : OrientedManifold.{u} 3,
    ¬ Nonempty (Y.carrier ≃ₜ S3) → capCount F Y = capCount G Y

theorem IsEquivalent.refl (F : Set (Set M.carrier)) : IsEquivalent F F := ⟨rfl, fun _ _ => rfl⟩

theorem IsEquivalent.symm {F G : Set (Set M.carrier)} (h : IsEquivalent F G) : IsEquivalent G F :=
  ⟨h.1.symm, fun Y hY => (h.2 Y hY).symm⟩

theorem IsEquivalent.trans {F G H : Set (Set M.carrier)} (h : IsEquivalent F G)
    (h' : IsEquivalent G H) : IsEquivalent F H :=
  ⟨h.1.trans h'.1, fun Y hY => (h.2 Y hY).trans (h'.2 Y hY)⟩

/-- The piece `B` is capped as the piece `P` is. -/
def IsCappedAs (P B : Set M.carrier) : Prop :=
  (IsTrivialPiece P → IsTrivialPiece B) ∧
    (¬ IsTrivialPiece P → ∀ Y : OrientedManifold.{u} 3, CapsTo P Y → CapsTo B Y)

variable {P B : Set M.carrier}

theorem IsCappedAs.isGoodPiece (h : IsCappedAs P B) (hP : IsGoodPiece P) : IsGoodPiece B := by
  by_cases ht : IsTrivialPiece P
  · exact .inl (h.1 ht)
  · exact .inr ((hP.resolve_left ht).imp fun Y hY => ⟨h.2 ht Y hY.1, hY.2⟩)

/-- Pieces capped alike are capped by the same manifolds other than the sphere. -/
theorem IsCappedAs.capsTo_iff (h : IsCappedAs P B) (hP : IsGoodPiece P) (hBo : IsOpen B)
    (hBc : IsPreconnected B) (hBn : B.Nonempty) {Y : OrientedManifold.{u} 3}
    (hY : ¬ Nonempty (Y.carrier ≃ₜ S3)) : CapsTo B Y ↔ CapsTo P Y := by
  refine ⟨fun hB => ?_, fun hPY =>
    h.2 (fun ht => hY (hPY.nonempty_homeomorph_of_trivial ht)) Y hPY⟩
  by_cases ht : IsTrivialPiece P
  · exact absurd (hB.nonempty_homeomorph_of_trivial (h.1 ht)) hY
  · obtain ⟨Y₀, hY₀, -⟩ := hP.resolve_left ht
    exact hY₀.of_homeomorphic ((h.2 ht Y₀ hY₀).unique hBo hBc hBn hB)

private theorem ncard_capsTo_replace {Rs : Set (Set M.carrier)} (hRs : Rs.Finite)
    (hB : B ∉ Rs) (hP : P ∉ Rs) {Y : OrientedManifold.{u} 3}
    (h : CapsTo B Y ↔ CapsTo P Y) :
    {R ∈ insert B Rs | CapsTo R Y}.ncard = {R ∈ insert P Rs | CapsTo R Y}.ncard := by
  have hins : ∀ C, CapsTo C Y → {R ∈ insert C Rs | CapsTo R Y} = insert C {R ∈ Rs | CapsTo R Y} :=
    fun C hC => by ext R; aesop
  have hnot : ∀ C, ¬ CapsTo C Y → {R ∈ insert C Rs | CapsTo R Y} = {R ∈ Rs | CapsTo R Y} :=
    fun C hC => by ext R; aesop
  have hfin : {R ∈ Rs | CapsTo R Y}.Finite := hRs.subset fun R hR => hR.1
  by_cases hPY : CapsTo P Y
  · rw [hins B (h.2 hPY), hins P hPY, ncard_insert_of_notMem (fun h => hB h.1) hfin,
      ncard_insert_of_notMem (fun h => hP h.1) hfin]
  · rw [hnot B (fun hBY => hPY (h.1 hBY)), hnot P hPY]

private theorem capCount_eq_of_trivial {Rs : Set (Set M.carrier)} {A : Set M.carrier}
    (hA : IsTrivialPiece A) {Y : OrientedManifold.{u} 3} (hY : ¬ Nonempty (Y.carrier ≃ₜ S3)) :
    {R ∈ insert A Rs | CapsTo R Y} = {R ∈ Rs | CapsTo R Y} := by
  ext R
  constructor
  · rintro ⟨rfl | hR, hc⟩
    · exact absurd (hc.nonempty_homeomorph_of_trivial hA) hY
    · exact ⟨hR, hc⟩
  · exact fun hR => ⟨.inr hR.1, hR.2⟩

variable [ConnectedSpace M.carrier]

omit [ConnectedSpace M.carrier] in
private theorem capsTo_transfer {U W V : Set M.carrier} {Y : OrientedManifold.{u} 3}
    (hU : IsOpen U) (hW : IsOpen W) (hWc : IsPreconnected W) (hV : IsOpen V) (hVn : V.Nonempty)
    (hVU : V ⊆ U) (hVW : V ⊆ W) [CompactSpace Y.carrier] {e e' : M.carrier → Y.carrier}
    (ho : M.orientation.PreservesOn Y.orientation e U) (he' : IsPuncturing W e')
    (heq : EqOn e' e V) : CapsTo W Y :=
  ⟨‹_›, e', he', preservesOn_of_isPreconnected M.isTopologicalManifold Y.isTopologicalManifold hW
    hWc he'.1 hV hVn hVW (preservesOn_congr
      (preservesOn_mono M.isTopologicalManifold ho hU hV hVU) fun _ hx => (heq hx).symm)⟩

variable {F : Set (Set M.carrier)} {S : Set M.carrier}

/-- A sphere off a decomposition may be added. -/
theorem IsDecomposition.insert (hF : IsDecomposition F) (hS : IsBicollared S)
    (hdisj : ∀ T ∈ F, Disjoint S T) :
    IsDecomposition (insert S F) ∧ IsEquivalent F (insert S F) := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have hSF : S ⊆ cut F := fun x hx ⟨T, hT, hxT⟩ => disjoint_left.1 (hdisj T hT) hx hxT
  have hSn : S ∉ F := fun h => hS.isConnected.nonempty.ne_empty (disjoint_self.1 (hdisj S h))
  have hF' : IsSphereFamily (Insert.insert S F) :=
    ⟨hF.isSphereFamily.finite.insert S, hF.isSphereFamily.pairwiseDisjoint.insert
      fun T hT _ => hdisj T hT, forall_mem_insert.2 ⟨hS, hF.isSphereFamily.isBicollared⟩⟩
  obtain ⟨x, hx⟩ := hS.isConnected.nonempty
  set P := connectedComponentIn (cut F) x
  have hPm : P ∈ cutComponents F := ⟨x, hSF hx, rfl⟩
  have hSP : S ⊆ P := hS.isConnected.isPreconnected.subset_connectedComponentIn hx hSF
  have hPo := hF.isSphereFamily.isOpen_of_mem hPm
  obtain ⟨hPc, hPn, -⟩ := cutComponents_spec hPm
  obtain ⟨c, hc, hcS, hcP⟩ := hS.exists_collar_subset hPo hSP
  -- the two new components, one trivial, the other capped as the old one
  obtain ⟨A, B, hAo, hBo, hAc, hBc, hAB, hun, hside, hA, hcap⟩ : ∃ A B : Set M.carrier,
      IsOpen A ∧ IsOpen B ∧ IsPreconnected A ∧ IsPreconnected B ∧ Disjoint A B ∧
        A ∪ B = P \ S ∧ (A.Nonempty ∧ B.Nonempty) ∧ IsTrivialPiece A ∧ IsCappedAs P B := by
    obtain ⟨x₀, -⟩ := isConnected_univ_S2.nonempty
    have hne : ∀ {A B : Set M.carrier}, ((∀ u t, 0 < t → c (u, t) ∈ B) ∧
        (∀ u t, t < 0 → c (u, t) ∈ A) ∨ (∀ u t, 0 < t → c (u, t) ∈ A) ∧
        ∀ u t, t < 0 → c (u, t) ∈ B) → A.Nonempty ∧ B.Nonempty := by
      rintro A B (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨_, h2 x₀ (-1) (by norm_num)⟩, ⟨_, h1 x₀ 1 one_pos⟩⟩
      · exact ⟨⟨_, h1 x₀ 1 one_pos⟩, ⟨_, h2 x₀ (-1) (by norm_num)⟩⟩
    by_cases hPt : IsTrivialPiece P
    · obtain ⟨e, he⟩ := hPt
      obtain ⟨A, B, hAo, hBo, hAc, hBc, hAB, hun, hside, hA, e', he', -⟩ := exists_split
        (Y := S3) .of_chartedSpace_euclideanSpace (fun d hd =>
          Manifold3.exists_ball_of_bicollar_sphere hd) hPo hPc he hc hcP
      exact ⟨A, B, hAo, hBo, hAc, hBc, hAB, hcS ▸ hun, hne hside, hA, fun _ => ⟨e', he'⟩,
        fun h => absurd ⟨e, he⟩ h⟩
    · obtain ⟨Y₀, hY₀, hirr⟩ := (hF.isGoodPiece P hPm).resolve_left hPt
      obtain ⟨hY₀c, e, he, ho⟩ := id hY₀
      obtain ⟨A, B, hAo, hBo, hAc, hBc, hAB, hun, hside, hA, e', he', V, hVB, hVo, hVn, heq⟩ :=
        exists_split Y₀.isTopologicalManifold hirr hPo hPc he hc hcP
      have hVP : V ⊆ P := hVB.trans fun y hy => (hun.subset (.inr hy)).1
      refine ⟨A, B, hAo, hBo, hAc, hBc, hAB, hcS ▸ hun, hne hside, hA, (absurd · hPt),
        fun _ Y hY => ?_⟩
      exact (capsTo_transfer hPo hBo hBc hVo hVn hVP hVB ho he' heq).of_homeomorphic
        (hY₀.unique hPo hPc hPn hY)
  set Rs := cutComponents F \ {P}
  have hsub : A ∪ B ⊆ P := hun.trans_subset sdiff_subset
  have hdRs : ∀ C ⊆ P, ∀ Q ∈ Rs, Disjoint C Q := fun C hC Q hQ =>
    (pairwiseDisjoint_cutComponents hPm hQ.1 (Ne.symm hQ.2)).mono_left hC
  have hcomp : cutComponents (Insert.insert S F) = Insert.insert A (Insert.insert B Rs) := by
    refine cutComponents_eq_of_partition
      (forall_mem_insert.2 ⟨hAo, forall_mem_insert.2
        ⟨hBo, fun Q hQ => hF.isSphereFamily.isOpen_of_mem hQ.1⟩⟩)
      (forall_mem_insert.2 ⟨hAc, forall_mem_insert.2
        ⟨hBc, fun Q hQ => (cutComponents_spec hQ.1).1⟩⟩)
      (forall_mem_insert.2 ⟨hside.1, forall_mem_insert.2
        ⟨hside.2, fun Q hQ => (cutComponents_spec hQ.1).2.1⟩⟩)
      (((pairwiseDisjoint_cutComponents.subset sdiff_subset).insert
        fun Q hQ _ => hdRs B (subset_union_right.trans hsub) Q hQ).insert fun Q hQ hne => ?_) ?_
    · rcases hQ with rfl | hQ
      · exact hAB
      · exact hdRs A (subset_union_left.trans hsub) Q hQ
    · rw [show cut (Insert.insert S F) = cut F \ S from by
        rw [cut, cut, sUnion_insert, compl_union, sdiff_eq, inter_comm],
        ← sUnion_cutComponents, ← insert_eq_of_mem hPm]
      simp only [sUnion_insert, Rs, ← union_assoc, hun]
      refine subset_antisymm (union_subset (fun y hy => ⟨.inl hy.1, hy.2⟩) ?_) ?_
      · rintro y ⟨Q, hQ, hy⟩
        exact ⟨.inr ⟨Q, hQ.1, hy⟩, fun hyS =>
          disjoint_left.1 (hdRs P Subset.rfl Q hQ) (hSP hyS) hy⟩
      · rintro y ⟨hy, hyS⟩
        by_cases hyP : y ∈ P
        · exact .inl ⟨hyP, hyS⟩
        · obtain ⟨Q, hQ, hyQ⟩ := hy.resolve_left hyP
          exact .inr ⟨Q, ⟨hQ, fun h => hyP (mem_singleton_iff.1 h ▸ hyQ)⟩, hyQ⟩
  have hfin : (cutComponents F).Finite := hF.isSphereFamily.finite_cutComponents
  have hfinRs : Rs.Finite := hfin.sdiff
  have hnRs : ∀ C ⊆ P, C.Nonempty → C ∉ Rs := fun C hC hCn hCRs =>
    hCn.ne_empty (disjoint_self.1 (hdRs C hC C hCRs))
  have hAn : A ∉ Insert.insert B Rs := by
    rintro (rfl | h)
    · exact hside.1.ne_empty (disjoint_self.1 hAB)
    · exact hnRs A (subset_union_left.trans hsub) hside.1 h
  have hBn := hnRs B (subset_union_right.trans hsub) hside.2
  have hPnRs : P ∉ Rs := fun h => h.2 rfl
  have hPins : Insert.insert P Rs = cutComponents F :=
    (insert_sdiff_singleton).trans (insert_eq_of_mem hPm)
  refine ⟨⟨hF', fun Q hQ => ?_⟩, ?_, fun Y hY => ?_⟩
  · rw [show cutComponents _ = _ from hcomp] at hQ
    rcases hQ with rfl | rfl | hQ
    · exact .inl hA
    · exact hcap.isGoodPiece (hF.isGoodPiece P hPm)
    · exact hF.isGoodPiece Q hQ.1
  · simp only [excess]
    rw [show cutComponents _ = _ from hcomp, ncard_insert_of_notMem hAn (hfinRs.insert B),
      ncard_insert_of_notMem hBn hfinRs, ncard_insert_of_notMem hSn hF.isSphereFamily.finite,
      ← hPins, ncard_insert_of_notMem hPnRs hfinRs]
    push_cast
    ring
  · simp only [capCount]
    rw [show cutComponents _ = _ from hcomp, capCount_eq_of_trivial hA hY,
      ncard_capsTo_replace hfinRs hBn hPnRs
        (hcap.capsTo_iff (hF.isGoodPiece P hPm) hBo hBc hside.2 hY), hPins]

/-- Disjoint families may be united. -/
theorem IsDecomposition.union (hF : IsDecomposition F) {G : Set (Set M.carrier)}
    (hG : IsSphereFamily G) (hd : ∀ S ∈ G, ∀ T ∈ F, S ≠ T → Disjoint S T) :
    IsDecomposition (F ∪ G) ∧ IsEquivalent F (F ∪ G) := by
  suffices ∀ G' : Set (Set M.carrier), G'.Finite → G' ⊆ G →
      IsDecomposition (F ∪ G') ∧ IsEquivalent F (F ∪ G') from this G hG.finite Subset.rfl
  intro G' hG'
  induction G', hG' using Set.Finite.induction_on with
  | empty => exact fun _ => by simpa using ⟨hF, IsEquivalent.refl F⟩
  | @insert S G' hSG' _ ih =>
    intro hsub
    obtain ⟨h1, h2⟩ := ih fun T hT => hsub (mem_insert_of_mem S hT)
    have hS : S ∈ G := hsub (mem_insert S G')
    rw [union_insert]
    by_cases hSF : S ∈ F ∪ G'
    · rw [insert_eq_of_mem hSF]
      exact ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := h1.insert (hG.isBicollared S hS) fun T hT => by
      have hne : S ≠ T := fun h => hSF (h ▸ hT)
      rcases hT with hT | hT
      · exact hd S hS T hT hne
      · exact hG.pairwiseDisjoint hS (hsub (mem_insert_of_mem S hT)) hne
    exact ⟨h3, h2.trans h4⟩

/-- Decompositions with disjoint spheres are equivalent. -/
theorem IsDecomposition.isEquivalent_of_disjoint (hF : IsDecomposition F)
    {G : Set (Set M.carrier)} (hG : IsDecomposition G)
    (hd : ∀ S ∈ G, ∀ T ∈ F, S ≠ T → Disjoint S T) : IsEquivalent F G := by
  obtain ⟨-, h1⟩ := hF.union hG.isSphereFamily hd
  obtain ⟨-, h2⟩ := hG.union hF.isSphereFamily fun S hS T hT hne => (hd T hT S hS hne.symm).symm
  rw [union_comm G F] at h2
  exact h1.trans h2.symm

/-- A sphere between two components of which one is trivial may be removed. -/
theorem IsDecomposition.remove (hF : IsDecomposition F) (hS : S ∈ F) {c : S2 × ℝ → M.carrier}
    (hc : IsOpenEmbedding c) (hcS : (range fun x => c (x, 0)) = S)
    (hcF : range c ⊆ cut (F \ {S})) {P Q : Set M.carrier} (hP : P ∈ cutComponents F)
    (hQ : Q ∈ cutComponents F) (hPQ : P ≠ Q) (hcP : ∀ u t, 0 < t → c (u, t) ∈ P)
    (hcQ : ∀ u t, t < 0 → c (u, t) ∈ Q) (hQt : IsTrivialPiece Q) :
    IsDecomposition (F \ {S}) ∧ IsEquivalent F (F \ {S}) := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have hF' : IsSphereFamily (F \ {S}) := ⟨hF.isSphereFamily.finite.sdiff,
    hF.isSphereFamily.pairwiseDisjoint.subset sdiff_subset,
    fun T hT => hF.isSphereFamily.isBicollared T hT.1⟩
  obtain ⟨hPc, hPn, hPcut⟩ := cutComponents_spec hP
  obtain ⟨hQc, hQn, hQcut⟩ := cutComponents_spec hQ
  have hPo := hF.isSphereFamily.isOpen_of_mem hP
  have hQo := hF.isSphereFamily.isOpen_of_mem hQ
  have hdPQ : Disjoint P Q := pairwiseDisjoint_cutComponents hP hQ hPQ
  have hoff : ∀ R ∈ cutComponents F, Disjoint R (range fun u => c (u, 0)) := fun R hR =>
    disjoint_left.2 fun x hxR hxS =>
      (cutComponents_spec hR).2.2 hxR ⟨S, hS, hcS.subset hxS⟩
  set W := P ∪ Q ∪ range c
  obtain ⟨x₀, -⟩ := isConnected_univ_S2.nonempty
  have hWo : IsOpen W := (hPo.union hQo).union hc.isOpen_range
  have hrc : IsPreconnected (range c) := by
    rw [← image_univ, ← univ_prod_univ]
    exact (isConnected_univ_S2.isPreconnected.prod isPreconnected_univ).image c
      hc.continuous.continuousOn
  have hWc : IsPreconnected W := by
    rw [show W = P ∪ range c ∪ Q from union_right_comm P Q (range c)]
    refine IsPreconnected.union' ?_ (hPc.union' ⟨c (x₀, 1), hcP _ _ one_pos, ⟨_, rfl⟩⟩ hrc) hQc
    exact ⟨c (x₀, -1), .inr ⟨_, rfl⟩, hcQ _ _ (by norm_num)⟩
  have hcap : IsCappedAs P W := by
    refine ⟨fun ⟨e, he⟩ => ?_, fun hPt Y hY => ?_⟩
    · obtain ⟨e', he', -⟩ := exists_merge (Y := S3) .of_chartedSpace_euclideanSpace hPo hQo hdPQ he
        hQt hc hcP hcQ (hoff P hP) (hoff Q hQ)
      exact ⟨e', he'⟩
    · obtain ⟨hYc, e, he, ho⟩ := hY
      obtain ⟨e', he', V, hVP, hVo, hVn, heq⟩ := exists_merge Y.isTopologicalManifold hPo hQo hdPQ
        he hQt hc hcP hcQ (hoff P hP) (hoff Q hQ)
      exact capsTo_transfer hPo hWo hWc hVo hVn hVP
        (hVP.trans (subset_union_left.trans subset_union_left)) ho he' heq
  set Rs := cutComponents F \ {P, Q}
  have hdRs : ∀ R ∈ Rs, Disjoint W R := fun R hR => by
    have h1 : Disjoint P R :=
      pairwiseDisjoint_cutComponents hP hR.1 fun h => hR.2 (h ▸ mem_insert P {Q})
    have h2 : Disjoint Q R :=
      pairwiseDisjoint_cutComponents hQ hR.1 fun h => hR.2 (h ▸ mem_insert_of_mem P rfl)
    refine (h1.union_left h2).union_left (disjoint_left.2 ?_)
    rintro _ ⟨⟨u, t⟩, rfl⟩ hxR
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact disjoint_left.1 h2 (hcQ u t h) hxR
    · exact disjoint_left.1 (hoff R hR.1) hxR ⟨u, rfl⟩
    · exact disjoint_left.1 h1 (hcP u t h) hxR
  have hcutF : cut F ⊆ cut (F \ {S}) := compl_subset_compl.2 (sUnion_mono sdiff_subset)
  have hcomp : cutComponents (F \ {S}) = Insert.insert W Rs := by
    refine cutComponents_eq_of_partition
      (forall_mem_insert.2 ⟨hWo, fun R hR => hF.isSphereFamily.isOpen_of_mem hR.1⟩)
      (forall_mem_insert.2 ⟨hWc, fun R hR => (cutComponents_spec hR.1).1⟩)
      (forall_mem_insert.2 ⟨⟨_, .inl (.inl hPn.some_mem)⟩,
        fun R hR => (cutComponents_spec hR.1).2.1⟩)
      ((pairwiseDisjoint_cutComponents.subset sdiff_subset).insert fun R hR _ => hdRs R hR) ?_
    refine subset_antisymm (sUnion_subset (forall_mem_insert.2
      ⟨union_subset (union_subset (hPcut.trans hcutF) (hQcut.trans hcutF)) hcF,
        fun R hR => (cutComponents_spec hR.1).2.2.trans hcutF⟩)) fun y hy => ?_
    by_cases hyF : y ∈ cut F
    · obtain ⟨R, hR, hyR⟩ := sUnion_cutComponents.superset hyF
      by_cases h : R = P ∨ R = Q
      · exact ⟨W, mem_insert _ _,
          h.elim (fun h => .inl (.inl (h ▸ hyR))) fun h => .inl (.inr (h ▸ hyR))⟩
      · exact ⟨R, mem_insert_of_mem _ ⟨hR, h⟩, hyR⟩
    · obtain ⟨T, hT, hyT⟩ := not_not.1 hyF
      rcases eq_or_ne T S with rfl | hne
      · obtain ⟨u, hu⟩ := hcS.superset hyT
        exact ⟨W, mem_insert _ _, .inr ⟨(u, 0), hu⟩⟩
      · exact absurd ⟨T, ⟨hT, hne⟩, hyT⟩ hy
  have hfin : (cutComponents F).Finite := hF.isSphereFamily.finite_cutComponents
  have hfinRs : Rs.Finite := hfin.sdiff
  have hWRs : W ∉ Rs := fun h =>
    (hPn.mono (subset_union_left.trans subset_union_left)).ne_empty (disjoint_self.1 (hdRs W h))
  have hPRs : P ∉ Rs := fun h => h.2 (mem_insert P {Q})
  have hQRs : Q ∉ Insert.insert P Rs := by
    rintro (h | h)
    · exact hPQ h.symm
    · exact h.2 (mem_insert_of_mem P rfl)
  have hPQins : Insert.insert Q (Insert.insert P Rs) = cutComponents F := by
    ext R
    refine ⟨?_, fun hR => ?_⟩
    · rintro (rfl | rfl | h)
      exacts [hQ, hP, h.1]
    · by_cases h : R = P ∨ R = Q
      · exact h.elim (fun h => .inr (.inl h)) .inl
      · exact .inr (.inr ⟨hR, h⟩)
  have hWn : W.Nonempty := ⟨_, .inl (.inl hPn.some_mem)⟩
  refine ⟨⟨hF', fun R hR => ?_⟩, ?_, fun Y hY => ?_⟩
  · rw [hcomp] at hR
    rcases hR with rfl | hR
    · exact hcap.isGoodPiece (hF.isGoodPiece P hP)
    · exact hF.isGoodPiece R hR.1
  · have hcard : F.ncard = (F \ {S}).ncard + 1 :=
      (ncard_sdiff_singleton_add_one hS hF.isSphereFamily.finite).symm
    simp only [excess]
    rw [hcomp, ← hPQins, hcard, ncard_insert_of_notMem hQRs (hfinRs.insert P),
      ncard_insert_of_notMem hPRs hfinRs, ncard_insert_of_notMem hWRs hfinRs]
    push_cast
    ring
  · simp only [capCount]
    rw [hcomp, ← hPQins, capCount_eq_of_trivial hQt hY,
      ← ncard_capsTo_replace hfinRs hWRs hPRs
        (hcap.capsTo_iff (hF.isGoodPiece P hP) hWo hWc hWn hY)]

omit [ConnectedSpace M.carrier] in
/-- A homeomorphism preserving orientation carries decompositions to decompositions with the same
invariants. -/
theorem IsDecomposition.image {M' : OrientedManifold.{u} 3} (hF : IsDecomposition F)
    (Φ : M.carrier ≃ₜ M'.carrier) (hΦ : M.orientation.PreservesOn M'.orientation Φ univ) :
    IsDecomposition ((Φ '' ·) '' F) ∧ excess ((Φ '' ·) '' F) = excess F ∧
      ∀ Y, capCount ((Φ '' ·) '' F) Y = capCount F Y := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have hinj : Function.Injective (Φ '' · : Set M.carrier → Set M'.carrier) :=
    image_injective.2 Φ.injective
  have hfam : IsSphereFamily ((Φ '' ·) '' F) := by
    refine ⟨hF.isSphereFamily.finite.image _, ?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
      exact (hF.isSphereFamily.pairwiseDisjoint hS hT fun h => hne (by rw [h])).image
        (Φ.injective.injOn (s := univ)) (subset_univ _) (subset_univ _)
    · rintro _ ⟨S, hS, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hF.isSphereFamily.isBicollared S hS
      exact ⟨Φ ∘ c, Φ.isOpenEmbedding.comp hc, range_comp Φ fun x => c (x, (0 : ℝ))⟩
  have hcut : cut ((Φ '' ·) '' F) = Φ '' cut F := by
    rw [cut, cut, Φ.image_compl, image_sUnion]
  have hcomp : cutComponents ((Φ '' ·) '' F) = (Φ '' ·) '' cutComponents F := by
    ext P
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hcut ▸ hy
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [hcut]; exact Φ.image_connectedComponentIn hx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Φ x, hcut ▸ mem_image_of_mem Φ hx,
        by rw [hcut]; exact Φ.image_connectedComponentIn hx⟩
  have hsymm : M'.orientation.PreservesOn M.orientation Φ.symm univ := by
    have := preservesOn_leftInverse isOpen_univ
      (Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hΦ
      (g := Φ.symm) fun x _ => Φ.symm_apply_apply x
    rwa [image_univ, Φ.range_coe] at this
  refine ⟨⟨hfam, ?_⟩, ?_, fun Y => ?_⟩
  · rw [hcomp]
    rintro _ ⟨P, hP, rfl⟩
    exact (hF.isGoodPiece P hP).imp (·.image Φ) fun ⟨Y, hY, hi⟩ =>
      ⟨Y, hY.image (hF.isSphereFamily.isOpen_of_mem hP) Φ hΦ, hi⟩
  · simp only [excess]
    rw [hcomp, ncard_image_of_injective _ hinj, ncard_image_of_injective _ hinj]
  · simp only [capCount]
    rw [hcomp, ← ncard_image_of_injective {P ∈ cutComponents F | CapsTo P Y} hinj]
    congr 1
    ext P
    constructor
    · rintro ⟨⟨Q, hQ, rfl⟩, hY⟩
      refine ⟨Q, ⟨hQ, ?_⟩, rfl⟩
      have h := hY.image (Φ.isOpenMap _ (hF.isSphereFamily.isOpen_of_mem hQ)) Φ.symm hsymm
      rwa [show Φ.symm '' (Φ '' Q) = Q from Φ.toEquiv.symm_image_image Q] at h
    · rintro ⟨Q, ⟨hQ, hY⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hQ, hY.image (hF.isSphereFamily.isOpen_of_mem hQ) Φ hΦ⟩

end Oriented

end KneserMilnor
