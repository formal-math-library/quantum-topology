/-
The values of the disk algebra of a compactly generated braided category.
-/
import Canon.Bridge.Proofs.SkeinHomology.LFPAlgebra

/-!
# The values of such an algebra on all families of disks

A morphism of planes to one plane is, up to a path, a projection followed by iterated
multiplications; a family of unions of planes receives a coCartesian morphism from a family of
planes.  So every morphism of families of disks has a compact value.

## Main results

* `FactorizationHomology.Bridge.range_le_LFPOp_of_isDiskAlgebraOf`: the values.
* `FactorizationHomology.Bridge.exists_LFPOp_of_isDiskAlgebraOf`: the algebra in `LFPOp k`.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite PrTensor
  PrTensor.PrOp.Fam InfinityCat InfinityCat.OperadicNerve Set

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- A morphism from planes to a union of planes goes through those planes. -/
theorem exists_comp_unionHom {D : Surface.{w} false} (c : DiskCover D) {N : ℕ}
    (h : planes.{w} N ⟶ OperadicNerve.Fam.singleObj _ _ D) :
    ∃ G : planes.{w} N ⟶ planes c.card, G ≫ c.unionHom = h := by
  choose a g hg using fun f : Surface.plane.{w} false ⟶ D => c.exists_plane_factor f
  let F : ∀ i, OperadicNerve.Fam.Component (planes.{w} N) (planes c.card) i := fun i =>
    Sum.map id (fun p => ⟨a p.2, g p.2⟩) (h.1 i)
  have key : ∀ i j f, F i = Sum.inr ⟨j, f⟩ → ∃ q k, h.1 i = Sum.inr ⟨q, k⟩ ∧
      f ≫ c.emb j = k := by
    intro i j f e
    rcases hi : h.1 i with x | ⟨q, k⟩
    · simp [F, hi] at e
    · simp only [F, hi, Sum.map_inr, Sum.inr.injEq] at e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e
      exact ⟨q, k, rfl, hg k⟩
  refine ⟨⟨F, fun i j f _ => Surface.injective_forget_map f,
    fun i i' j f f' hne e e' => ?_⟩, Subtype.ext (funext fun i => ?_)⟩
  · obtain ⟨q, k, hk, rfl⟩ := key i j f e
    obtain ⟨q', k', hk', rfl⟩ := key i' j f' e'
    obtain rfl : q = q' := Subsingleton.elim (α := Fin 1) q q'
    have hd := h.2.2 i i' q _ _ hne hk hk'
    rw [OperadicNerve.Fam.range_map_comp, OperadicNerve.Fam.range_map_comp] at hd
    exact Disjoint.of_image hd
  · refine (OperadicNerve.Fam.comp_apply _ _ i).trans ?_
    rcases hi : h.1 i with x | ⟨q, k⟩
    · simp [F, hi, OperadicNerve.Fam.compComponent]
    · obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) q 0
      change OperadicNerve.Fam.compComponent (F i) _ = _
      simp only [F, hi, Sum.map_inr]
      refine (OperadicNerve.Fam.compComponent_inr_of_eq_inr _
        (show c.unionHom.1 (a k) = Sum.inr ⟨0, c.emb (a k)⟩ from rfl)).trans ?_
      rw [hg]

/-- The planes of a family of unions of planes exhibit it as their disjoint union. -/
theorem isCoCartesianEdge_union
    (X : {X : surfClass.{w}.Wide // ∀ i, Surface.IsDiskUnion false (X.fam.2 i)}) :
    IsCoCartesianEdge (proj (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) (OperadicNerve.edge (diskCutting.union X)) := by
  refine isCoCartesianEdge_edge_of_forall_isDisjointUnion _ fun j inc hinc => ?_
  refine Surface.isDisjointUnion_of_cover inc (fun i i' hne => ?_) (eq_univ_of_forall fun x => ?_)
  · exact (diskCutting.union X).2.2 i.1 i'.1 j _ _ (fun e => hne (Subtype.ext e)) (hinc i)
      (hinc i')
  · obtain ⟨b, p, hp⟩ := (chosenCover (X.1.fam.2 j) (X.2 j)).exists_eq x
    have hi : Fam.Hom.index (diskCutting.union X) (diskCutting.place X ⟨j, b⟩) = some j :=
      Fam.Hom.index_of_eq_inr _ (diskCutting.union_place X j b)
    refine mem_iUnion.2 ⟨⟨_, hi⟩, p, ?_⟩
    have e := eq_of_heq (Sigma.mk.inj
      (Sum.inr.inj ((hinc ⟨_, hi⟩).symm.trans (diskCutting.union_place X j b)))).2
    rw [e]
    exact hp

variable {k : Type w} [CommRing k]
  {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  (hA : IsDiskAlgebraOf 𝔸 A θ) (hA₀ : IsLocallyFinitelyPresentable.{w} A.carrier)
  (hone : IsFinitelyPresentable.{w} (𝟙_ A.carrier))
  (hten : ∀ a b : A.carrier, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
    IsFinitelyPresentable.{w} (a ⊗ b))

include hA hA₀ hone

theorem isLFPValue_planes (n : ℕ) : IsLFPValue 𝔸 (planesFamObj n) :=
  isLFPValue_of_members hA.1 _ fun _ => (isLFPMap_unitMap hA hA₀ hone).target

theorem isLFPMap_of_index_eq_single {l : ℕ} (j : Fin l) (φ : planes.{w + 1} l ⟶ planes 1)
    (h : ∀ i, Fam.Hom.index φ i = if i = j then some 0 else none) :
    IsLFPMap 𝔸 (X := planesFamObj l) (Y := planesFamObj 1) φ := by
  let m : planes.{w + 1} l ⟶ planes 1 := OperadicNerve.Fam.memberHom (planes.{w + 1} l) j
  obtain ⟨p, -⟩ := exists_tamePath_one φ m fun i =>
    (h i).trans (OperadicNerve.Fam.index_memberHom (planes.{w + 1} l) j i).symm
  exact IsLFPMap.of_path p (isLFPMap_of_isCoCartesianEdge hA.1
    (isCoCartesianEdge_memberHom (planesFamObj l) j) (isLFPValue_planes hA hA₀ hone l))

theorem isLFPMap_keepHom {r l : ℕ} {ι : Fin r → Fin l} (hι : Function.Injective ι) :
    IsLFPMap 𝔸 (X := planesFamObj l) (Y := planesFamObj r) (keepHom ι) :=
  isLFPMap_of_members hA.1 (isLFPValue_planes hA hA₀ hone l) fun j => by
    refine isLFPMap_of_index_eq_single hA hA₀ hone (ι j) _ fun i => ?_
    refine (Fam.Hom.index_comp _ _ i).trans ?_
    by_cases h : ∃ q, ι q = i
    · obtain ⟨q, rfl⟩ := h
      rw [(index_keepHom hι q).1]
      refine (OperadicNerve.Fam.index_memberHom (planes.{w + 1} r) j q).trans ?_
      simp only [hι.eq_iff]
    · push Not at h
      rw [(index_keepHom_of_notMem h).1, if_neg fun e => h j e.symm]
      rfl

include hten

theorem isLFPMap_planes_one {l : ℕ} (φ : planes.{w + 1} l ⟶ planes 1) :
    IsLFPMap 𝔸 (X := planesFamObj l) (Y := planesFamObj 1) φ := by
  classical
  suffices key : ∀ (r l : ℕ) (φ : planes.{w + 1} l ⟶ planes 1),
      (Finset.univ.filter fun i => Fam.Hom.index φ i = some 0).card = r →
        IsLFPMap 𝔸 (X := planesFamObj l) (Y := planesFamObj 1) φ from key _ l φ rfl
  intro r
  induction r using Nat.strong_induction_on with | _ r ih => ?_
  intro l φ hr
  let S : Finset (Fin l) := Finset.univ.filter fun i => Fam.Hom.index φ i = some 0
  let ι : Fin r → Fin l := S.orderEmbOfFin hr
  have hι : Function.Injective ι := (S.orderEmbOfFin hr).injective
  have hin : ∀ j, Fam.Hom.index φ (ι j) = some 0 := fun j =>
    (Finset.mem_filter.1 (S.orderEmbOfFin_mem hr j)).2
  have hout : ∀ i, (∀ j, ι j ≠ i) → Fam.Hom.index φ i = none := fun i hi => by
    by_contra hne
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hne
    have hmem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i,
      hq.trans (congrArg some (Subsingleton.elim _ _))⟩
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hr] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact hi j hj
  obtain ⟨e, -, heq⟩ := exists_keepHom_comp φ hι hin hout
  rw [heq]
  refine IsLFPMap.comp (Y := planesFamObj r) (isLFPMap_keepHom hA hA₀ hone hι) ?_
  have reduce : ∀ ψ : planes.{w + 1} r ⟶ planes 1,
      (∀ i, Fam.Hom.index ψ i = some 0) → IsLFPMap 𝔸 (X := planesFamObj r)
        (Y := planesFamObj 1) ψ → IsLFPMap 𝔸 (X := planesFamObj r) (Y := planesFamObj 1)
          e.toHom := fun ψ hψ h => by
    obtain ⟨p, -⟩ := exists_tamePath_one e.toHom ψ fun i =>
      ((congrArg some (Subsingleton.elim (e.index i) 0)) : some (e.index i) = some 0).trans
        (hψ i).symm
    exact IsLFPMap.of_path p h
  rcases r with _ | _ | _ | r
  · exact reduce _ (fun i => i.elim0) (isLFPMap_unitMap hA hA₀ hone)
  · exact reduce (𝟙 _) (fun i => congrArg some (Subsingleton.elim (α := Fin 1) i 0))
      (isLFPMap_id (isLFPValue_planes hA hA₀ hone 1))
  · exact reduce mulMap.toHom (fun _ => rfl) (isLFPMap_mulMap hA hA₀ hten)
  let f : Fin (r + 3) → Option (Fin 2) := fun i => if i = 0 then some 0 else some 1
  have he : ∀ i, Fam.Hom.index e.toHom.{w + 1} i = some 0 := fun i =>
    congrArg some (Subsingleton.elim (e.index i) 0)
  let g : planes.{w + 1} (r + 3) ⟶ planes 2 :=
    planesHomOfMaps f (isPlaneEmbedding_planeMemberMap e.toHom) fun i i' _ hne _ _ =>
      planeMemberMap_ne hne (he i) (he i')
  have hg : ∀ i, Fam.Hom.index g i = f i := index_planesHomOfMaps _ _ _
  refine reduce (g ≫ mulMap.toHom) (fun i => ?_) ?_
  · refine (Fam.Hom.index_comp _ _ i).trans ?_
    rw [hg]
    simp only [f]
    split_ifs <;> rfl
  refine IsLFPMap.comp (Y := planesFamObj 2) ?_ (isLFPMap_mulMap hA hA₀ hten)
  refine isLFPMap_of_members hA.1 (isLFPValue_planes hA hA₀ hone _) fun j => ?_
  refine ih _ ?_ _ _ rfl
  have hidx : ∀ i, Fam.Hom.index (g ≫ OperadicNerve.Fam.memberHom (planes.{w + 1} 2) j) i =
      (f i).bind fun q => if q = j then some 0 else none := fun i => by
    refine (Fam.Hom.index_comp _ _ i).trans ?_
    rw [hg]
    exact congrArg (Option.bind (f i))
      (funext fun q => OperadicNerve.Fam.index_memberHom (planes.{w + 1} 2) j q)
  refine lt_of_lt_of_eq (Finset.card_lt_univ_of_notMem
    (x := (if j = (0 : Fin 2) then 1 else 0 : Fin (r + 3))) fun hmem => ?_) (Fintype.card_fin _)
  have h := (hidx _).symm.trans (Finset.mem_filter.1 hmem).2
  have key : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
  obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := key j
  · simp [f] at h
  · simp [f] at h

theorem isLFPMap_planes {l n : ℕ} (φ : planes.{w + 1} l ⟶ planes n) :
    IsLFPMap 𝔸 (X := planesFamObj l) (Y := planesFamObj n) φ :=
  isLFPMap_of_members hA.1 (isLFPValue_planes hA hA₀ hone l) fun _ =>
    isLFPMap_planes_one hA hA₀ hone hten _

omit hten in
/-- The value of every family of disks is locally finitely presentable. -/
theorem isLFPValue_of_isDiskAlgebraOf (X : DiskFamObj.{w}) : IsLFPValue 𝔸 X :=
  isLFPValue_of_members hA.1 X fun j => by
    obtain ⟨c⟩ := nonempty_diskCover (X.2 j)
    exact (isLFPMap_of_isCoCartesianEdge hA.1 (X := planesFamObj c.card) (Y := memberObj X j)
      (f := c.unionHom) c.isCoCartesianEdge_unionHom (isLFPValue_planes hA hA₀ hone _)).target

/-- The value of every morphism of families of disks is compact. -/
theorem isLFPMap_of_isDiskAlgebraOf {X Y : DiskFamObj.{w}} (f : X.1 ⟶ Y.1) :
    IsLFPMap 𝔸 f := by
  refine isLFPMap_of_members hA.1 (isLFPValue_of_isDiskAlgebraOf hA hA₀ hone X) fun j => ?_
  let X' : {Z : surfClass.{w}.Wide // ∀ i, Surface.IsDiskUnion false (Z.fam.2 i)} :=
    ⟨⟨X.1⟩, X.2⟩
  let N := diskCutting.flatCard X'
  let u : planes.{w + 1} N ⟶ X.1 := diskCutting.union X'
  obtain ⟨c⟩ := nonempty_diskCover (Y.2 j)
  let h : planes.{w + 1} N ⟶ OperadicNerve.Fam.singleObj _ _ (Y.1.2 j) :=
    u ≫ f ≫ OperadicNerve.Fam.memberHom Y.1 j
  obtain ⟨G, hG⟩ := exists_comp_unionHom c h
  have hh : IsLFPMap 𝔸 (X := planesFamObj N) (Y := memberObj Y j) h := hG ▸
    IsLFPMap.comp (Y := planesFamObj c.card) (isLFPMap_planes hA hA₀ hone hten G)
      (isLFPMap_of_isCoCartesianEdge hA.1 (X := planesFamObj c.card) (Y := memberObj Y j)
        (f := c.unionHom) c.isCoCartesianEdge_unionHom (isLFPValue_planes hA hA₀ hone _))
  exact isLFPMap_of_comp hA.1 (X := planesFamObj N) (f := u) (isCoCartesianEdge_union X') hh

/-- **The algebra of a braided category whose compact objects generate it and are closed under
tensor products takes its values in locally finitely presentable categories.** -/
theorem range_le_LFPOp_of_isDiskAlgebraOf :
    SSet.Subcomplex.range 𝔸 ≤ LFPOp.{w} k := by
  rintro d _ ⟨x, rfl⟩
  refine mem_LFPOp_of_forall_edge _ fun e => ?_
  rw [← NatTrans.naturality_apply]
  generalize (Disk2Op.{w + 1} false false : SSet.{w + 2}).map e.op x = z
  obtain ⟨X, Y, F, hF⟩ := exists_edge_eq z.1
  have hX : IsDiskFamily X :=
    (congrArg IsDiskFamily ((congrArg OperadicNerve.family ((congrArg
      ((OperadicNerve (Surface.forget false) (Surface.continuous_comp false)).δ 1) hF).trans
        (OperadicNerve.δ_one_edge F))).trans (OperadicNerve.family_vertex X))).mp
      (z.2 (SimplexCategory.δ 1))
  have hY : IsDiskFamily Y :=
    (congrArg IsDiskFamily ((congrArg OperadicNerve.family ((congrArg
      ((OperadicNerve (Surface.forget false) (Surface.continuous_comp false)).δ 0) hF).trans
        (OperadicNerve.δ_zero_edge F))).trans (OperadicNerve.family_vertex Y))).mp
      (z.2 (SimplexCategory.δ 0))
  obtain rfl : z = diskEdge (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) F := Subtype.ext hF
  exact isLFPMap_of_isDiskAlgebraOf hA hA₀ hone hten (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) F

/-- **The algebra in `LFPOp k`.** -/
theorem exists_LFPOp_of_isDiskAlgebraOf :
    ∃ 𝔹 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ (LFPOp.{w} k : SSet.{w + 2}),
      𝔹 ≫ (LFPOp k).ι = 𝔸 ∧
        IsDiskAlgebra false false ((LFPOp k).ι ≫ PrOp.proj k) 𝔹 := by
  let 𝔹 := SSet.Subcomplex.lift 𝔸 (range_le_LFPOp_of_isDiskAlgebraOf hA hA₀ hone hten)
  have he : 𝔹 ≫ (LFPOp k).ι = 𝔸 := SSet.Subcomplex.lift_ι _ _
  refine ⟨𝔹, he, isSymmetricMonoidal_LFPOp k, ?_, fun e h => ?_⟩
  · rw [← Category.assoc, he]
    exact hA.1.2.1
  · exact isCoCartesianEdge_LFPOp _ (hA.1.2.2 e h)

end FactorizationHomology.Bridge

end
