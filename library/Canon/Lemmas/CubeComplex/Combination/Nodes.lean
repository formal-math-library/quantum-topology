/-
Compatible families from exact covers of the node systems.
-/
import Canon.Lemmas.CubeComplex.Combination.EdgeKernel
import Canon.Lemmas.CubeComplex.Filling.Restrict
import Canon.Lemmas.GroupTheory.TreeSeparability.Compatible
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Exact covers at the nodes of a tree

Let a group act on a halfspace system and on a tree, with common cores for the edges inside
invariant sets of the nodes. The stabiliser of a node with the system cut down to its set and the
cores of its edges is a core family. If core families have exact covers, their kernels agree from
the two sides of each edge and give deep compatible families.

## Main definitions

* `CubeComplex.ExactCover.HasExactCovers`: the statement used for each node.

## Main results

* `CubeComplex.ExactCover.exists_compatible_of_cores`
-/

open MulAction CubeComplex.HalfspaceSystem
open scoped Classical

universe u

namespace CubeComplex.ExactCover

/-- Deep families of a core family have exact covers: a normal subgroup of finite index meets
each stabiliser in the kernel of its core. -/
def HasExactCovers {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]
    (X : HalfspaceSystem V P) (C : α → Set V) : Prop :=
  ∃ T₁ : α → Subgroup G, IsFamily G T₁ ∧ ∀ J, IsFamily G J → (∀ a, J a ≤ T₁ a) →
    ∃ E₁ : α → Subgroup G, IsFamily G E₁ ∧ ∀ E, IsFamily G E → (∀ a, E a ≤ E₁ a) →
      ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧
        ∀ a, U ⊓ stabilizer G a = coreKernel X (C a) (J a) (E a)

section

variable {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]

variable (G) in
/-- The kernel of an edge where the classes are colourings. -/
noncomputable def edgeKernel (X : HalfspaceSystem V P) (Y : α → α → Set V) (a b : α)
    (J E : Subgroup G) : Subgroup G :=
  if ∀ M, X.IsColouring (Y a b) (classColour X (Y a b) J M)
  then coreKernel X (Y a b) J E ⊓ E else ⊥

variable {X : HalfspaceSystem V P} {T : SimpleGraph α} {Y : α → α → Set V}
  (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))

include hstep in
/-- Translation is a map of the system. -/
theorem systemMap_smul (g : G) :
    SystemMap X X (MulAut.conj g).toMonoidHom (g • ·) (g • ·) where
  injective_vertex := MulAction.injective g
  injective_wall := MulAction.injective g
  injective_group := (MulAut.conj g).injective
  map_smul γ v := by simp [mul_smul]
  map_smul_wall γ q := by simp [mul_smul]
  side_ne_iff q v w := (side_smul_ne_iff hstep g q v w).symm
  exists_wall _ _ p _ := ⟨g⁻¹ • p, smul_inv_smul g p⟩

include hstep in
/-- The kernel of an edge is equivariant. -/
theorem map_conj_edgeKernel (g : G) {a b : α} (hconv : X.IsConvex (Y (g • a) (g • b)))
    (hY : ∀ v, g • v ∈ Y (g • a) (g • b) ↔ v ∈ Y a b) (J E : Subgroup G) :
    (edgeKernel G X Y a b J E).map (MulAut.conj g).toMonoidHom =
      edgeKernel G X Y (g • a) (g • b) (J.map (MulAut.conj g).toMonoidHom)
        (E.map (MulAut.conj g).toMonoidHom) := by
  have hpre : (g • ·) ⁻¹' Y (g • a) (g • b) = Y a b := Set.ext hY
  have hrange : Y (g • a) (g • b) ⊆ Set.range (g • · : V → V) := fun v _ =>
    ⟨g⁻¹ • v, smul_inv_smul g v⟩
  have hiff := (systemMap_smul hstep g).isColouring_iff hconv hrange J
  rw [hpre] at hiff
  by_cases h : ∀ M, X.IsColouring (Y a b) (classColour X (Y a b) J M)
  · rw [edgeKernel, if_pos h, edgeKernel, if_pos (hiff.2 h),
      Subgroup.map_inf _ _ _ (MulAut.conj g).injective]
    have := (systemMap_smul hstep g).map_coreKernel hconv hrange J E (hiff.2 h)
    rw [hpre] at this
    rw [this]
  · rw [edgeKernel, if_neg h, edgeKernel, if_neg (mt hiff.1 h), Subgroup.map_bot]

variable (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
  (hstab : ∀ v : V, (stabilizer G v : Set G).Finite)
  (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
  (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
  {C : α → Set V}
  (hYsmul : ∀ (g : G) a b, T.Adj a b → ∀ v ∈ Y a b, g • v ∈ Y (g • a) (g • b))
  (hY : ∀ a b, T.Adj a b → Y a b = Y b a ∧ X.IsConvex (Y a b) ∧ (Y a b).Nonempty ∧
    Y a b ⊆ C a ∧ ∃ F : Set V, F.Finite ∧
      ∀ v ∈ Y a b, ∃ g ∈ stabilizer G a ⊓ stabilizer G b, g • v ∈ F)
  (hCsmul : ∀ (g : G) a, ∀ v ∈ C a, g • v ∈ C (g • a))
  (hC : ∀ a, X.IsConvex (C a) ∧ (C a).Nonempty ∧
    ∃ F : Set V, F.Finite ∧ ∀ v ∈ C a, ∃ g ∈ stabilizer G a, g • v ∈ F)
  (hhyp : ∀ a : α, Group.IsWordHyperbolic (stabilizer G a))
  (hsep : ∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizer G a))
  (hacyl : ∀ a b c, T.Adj a b → T.Adj a c → b ≠ c →
    ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G).Finite)
  (hexact : ∀ {G' V' P' α' : Type u} [Group G'] [MulAction G' V'] [MulAction G' P']
    [MulAction G' α'] {X' : HalfspaceSystem V' P'} {C' : α' → Set V'},
    IsCoreFamily G' X' C' → HasExactCovers (G := G') X' C')

include hstep hnext hstab hadj hloc hYsmul hY hCsmul hC hhyp hsep hacyl hexact in
/-- **Node statement.** Deep families at a node are cut out as the kernels of its edges. -/
theorem exists_exact_node (a : α) :
    ∃ T₁ : α → Subgroup G, SimpleGraph.IsTree.IsEdgeFamily G T a T₁ ∧
      ∀ Tf : α → Subgroup G, SimpleGraph.IsTree.IsEdgeFamily G T a Tf →
        (∀ b, T.Adj a b → Tf b ≤ T₁ b) →
      ∃ E₁ : α → Subgroup G, SimpleGraph.IsTree.IsEdgeFamily G T a E₁ ∧
      ∀ E : α → Subgroup G, SimpleGraph.IsTree.IsEdgeFamily G T a E →
        (∀ b, T.Adj a b → E b ≤ E₁ b) →
      ∃ U : Subgroup G, U ≤ stabilizer G a ∧ U.relIndex (stabilizer G a) ≠ 0 ∧
        (∀ h ∈ stabilizer G a, ∀ x ∈ U, h * x * h⁻¹ ∈ U) ∧
        ∀ b, T.Adj a b → U ⊓ stabilizer G b = edgeKernel G X Y a b (Tf b) (E b) := by
  obtain ⟨hCc, hCne, FC, hFC, hCcov⟩ := hC a
  let W : SubMulAction (stabilizer G a) V :=
    { carrier := C a
      smul_mem' := fun g v hv => by
        have h := hCsmul (g : G) a v hv
        rwa [show (g : G) • a = a from g.2] at h }
  let Q : SubMulAction (stabilizer G a) P :=
    { carrier := {p | X.CutsSet (C a) p}
      smul_mem' := fun g p hp =>
        HalfspaceSystem.CutsSet.smul hstep (g : G) (fun v hv => W.smul_mem g hv) hp }
  let A : SubMulAction (stabilizer G a) α :=
    { carrier := {b | T.Adj a b}
      smul_mem' := fun g b hb => by
        have h := hadj (g : G) a b hb
        rwa [show (g : G) • a = a from g.2] at h }
  have hQ : ∀ p, ∀ v ∈ (W : Set V), ∀ w ∈ (W : Set V), X.side p v ≠ X.side p w → p ∈ (Q : Set P) :=
    fun p v hv w hw h => ⟨v, hv, w, hw, h⟩
  let X' : HalfspaceSystem W Q := X.restrict hCc hQ
  have f : SystemMap X' X (Subgroup.subtype (stabilizer G a)) (Subtype.val : W → V)
      (Subtype.val : Q → P) :=
    { injective_vertex := Subtype.val_injective
      injective_wall := Subtype.val_injective
      injective_group := Subgroup.subtype_injective _
      map_smul := fun _ _ => rfl
      map_smul_wall := fun _ _ => rfl
      side_ne_iff := fun _ _ _ => Iff.rfl
      exists_wall := fun v w p h => ⟨⟨p, hQ p v v.2 w w.2 h⟩, rfl⟩ }
  let C' : A → Set W := fun b => Subtype.val ⁻¹' Y a b.1
  have hmapA : ∀ b : A, (stabilizer (stabilizer G a) b).map (Subgroup.subtype _) =
      stabilizer G a ⊓ stabilizer G b.1 := fun b => by
    refine SetLike.ext fun g => Iff.intro ?_ ?_
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, congrArg Subtype.val hx⟩
    · exact fun hg => ⟨⟨g, hg.1⟩, Subtype.ext hg.2, rfl⟩
  have hstepW : ∀ (g : stabilizer G a) {v p w}, X'.Step v p w →
      X'.Step (g • v) (g • p) (g • w) := fun g {_ _ _} h =>
    f.step_iff.1 (hstep (g : G) (f.step_iff.2 h))
  have hcore : IsCoreFamily (stabilizer G a) X' C' :=
    { hyperbolic := hhyp a
      separable := hsep a
      smul_step := hstepW
      finite_next := fun v => ((hnext v.1).preimage Subtype.val_injective.injOn).subset
        fun p ⟨w, hw⟩ => ⟨w.1, f.step_iff.2 hw⟩
      finite_stabilizer := fun v =>
        ((hstab v.1).preimage Subtype.val_injective.injOn).subset fun g hg =>
          congrArg Subtype.val (hg : g • v = v)
      finite_orbits := by
        have : Finite {v : W // v.1 ∈ FC} :=
          Set.finite_coe_iff.2 (hFC.preimage Subtype.val_injective.injOn)
        refine Finite.of_surjective (fun v : {v : W // v.1 ∈ FC} =>
          (Quotient.mk'' v.1 : orbitRel.Quotient (stabilizer G a) W)) fun q => ?_
        induction q using Quotient.inductionOn' with
        | _ v =>
          obtain ⟨h, hh, hv⟩ := hCcov v.1 v.2
          exact ⟨⟨(⟨h, hh⟩ : stabilizer G a) • v, hv⟩,
            Quotient.sound (orbitRel_apply.2 ⟨⟨h, hh⟩, rfl⟩)⟩
      nonempty := ⟨⟨hCne.some, hCne.some_mem⟩⟩
      finite_cores := by
        obtain ⟨B, hB, hBcov⟩ := hloc a
        have : Finite {b : A // b.1 ∈ B} :=
          Set.finite_coe_iff.2 (hB.preimage Subtype.val_injective.injOn)
        refine Finite.of_surjective (fun b : {b : A // b.1 ∈ B} =>
          (Quotient.mk'' b.1 : orbitRel.Quotient (stabilizer G a) A)) fun q => ?_
        induction q using Quotient.inductionOn' with
        | _ b =>
          obtain ⟨h, hh, hb⟩ := hBcov b.1 b.2
          exact ⟨⟨(⟨h, hh⟩ : stabilizer G a) • b, hb⟩,
            Quotient.sound (orbitRel_apply.2 ⟨⟨h, hh⟩, rfl⟩)⟩
      smul_mem := fun g b v hv => by
        have h := hYsmul (g : G) a b.1 b.2 v.1 hv
        rwa [show (g : G) • a = a from g.2] at h
      convex := fun b v hv w hw x hx => (hY a b.1 b.2).2.1 _ hv _ hw x.1 fun p hp => by
        by_contra hne
        exact hne (hx ⟨p, ⟨x.1, x.2, v.1, v.2, hne⟩⟩ hp)
      core_nonempty := fun b => by
        obtain ⟨v, hv⟩ := (hY a b.1 b.2).2.2.1
        exact ⟨⟨v, (hY a b.1 b.2).2.2.2.1 hv⟩, hv⟩
      cofinite := fun b => by
        obtain ⟨F, hF, hcov⟩ := (hY a b.1 b.2).2.2.2.2
        refine ⟨Subtype.val ⁻¹' F, hF.preimage Subtype.val_injective.injOn, fun v hv => ?_⟩
        obtain ⟨g, hg, hgv⟩ := hcov v.1 hv
        exact ⟨⟨g, hg.1⟩, Subtype.ext hg.2, hgv⟩
      malnormal := fun b c hbc =>
        ((hacyl a b.1 c.1 b.2 c.2 fun h => hbc (Subtype.ext h)).preimage
          Subtype.val_injective.injOn).subset fun g hg =>
            ⟨⟨g.2, congrArg Subtype.val (hg.1 : g • b = b)⟩,
              congrArg Subtype.val (hg.2 : g • c = c)⟩ }
  -- families of the node and edge families
  let up : (A → Subgroup (stabilizer G a)) → α → Subgroup G := fun N b =>
    if hb : T.Adj a b then (N ⟨b, hb⟩).map (Subgroup.subtype _) else ⊤
  have hup : ∀ N, IsFamily (stabilizer G a) N → SimpleGraph.IsTree.IsEdgeFamily G T a (up N) := by
    intro N hN
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun h hh b hb x hx => ?_⟩
    · simp only [up, dif_pos hb]
      rw [← hmapA ⟨b, hb⟩]
      exact Subgroup.map_mono (hN.le_stabilizer _)
    · simp only [up, dif_pos hb]
      rw [show stabilizer G a ⊓ stabilizer G b =
        (stabilizer (stabilizer G a) (⟨b, hb⟩ : A)).map (Subgroup.subtype _) from
          (hmapA ⟨b, hb⟩).symm,
        Subgroup.relIndex_map_map_of_injective _ _ (Subgroup.subtype_injective _)]
      exact hN.relIndex_ne_zero _
    · simp only [up, dif_pos hb] at hx
      have hb' : T.Adj a (h • b) := A.smul_mem ⟨h, hh⟩ hb
      simp only [up, dif_pos hb']
      obtain ⟨x, hx, rfl⟩ := hx
      refine ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, ?_, rfl⟩
      exact (hN.mem_smul_iff ⟨h, hh⟩ ⟨b, hb⟩ _).2 (by simpa [mul_assoc] using hx)
  have hdown : ∀ F, SimpleGraph.IsTree.IsEdgeFamily G T a F →
      IsFamily (stabilizer G a) (fun b : A => (F b.1).subgroupOf (stabilizer G a)) ∧
        ∀ b : A, ((F b.1).subgroupOf (stabilizer G a)).map (Subgroup.subtype _) = F b.1 := by
    intro F hF
    have hle : ∀ b : A, F b.1 ≤ stabilizer G a := fun b => (hF.1 b.1 b.2).trans inf_le_left
    have hmap : ∀ b : A,
        ((F b.1).subgroupOf (stabilizer G a)).map (Subgroup.subtype _) = F b.1 := fun b =>
      Subgroup.map_subgroupOf_eq_of_le (hle b)
    refine ⟨⟨fun b x hx => Subtype.ext (hF.1 b.1 b.2 hx).2, fun b => ?_, fun g b x => ?_⟩, hmap⟩
    · rw [← Subgroup.relIndex_map_map_of_injective _ _ (Subgroup.subtype_injective _), hmap,
        hmapA]
      exact hF.2.1 b.1 b.2
    · refine ⟨fun hx => ?_, fun hx => ?_⟩
      · have h := hF.2.2 (g : G)⁻¹ (inv_mem g.2) ((g : G) • b.1) (A.smul_mem g b.2) _ hx
        simpa [Subgroup.mem_subgroupOf, Subgroup.smul_def] using h
      · have h := hF.2.2 (g : G) g.2 b.1 b.2 _ hx
        simpa [Subgroup.mem_subgroupOf, Subgroup.smul_def, mul_assoc] using h
  obtain ⟨δ, K, D, -⟩ := hcore.exists_constants
  obtain ⟨N, hN⟩ := hcore.exists_threshold K D
  obtain ⟨T₁, hT₁, hT₁'⟩ := hexact hcore
  have := hN.normal
  have := hN.finiteIndex
  have hNfam : IsFamily (stabilizer G a) fun b : A =>
      T₁ b ⊓ (N ⊓ stabilizer (stabilizer G a) b) := by
    refine ⟨fun b => inf_le_left.trans (hT₁.le_stabilizer b), fun b => ?_, fun g b x => ?_⟩
    · refine Subgroup.relIndex_inf_ne_zero (hT₁.relIndex_ne_zero b) ?_
      rw [Subgroup.inf_relIndex_right]
      exact fun h => Subgroup.FiniteIndex.index_ne_zero (H := N)
        (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
    · simp only [Subgroup.mem_inf, hT₁.mem_smul_iff g b x, mem_stabilizer_iff]
      refine and_congr_right fun _ => and_congr ?_ ?_
      · exact ⟨fun hx => by simpa using Subgroup.Normal.conj_mem ‹N.Normal› x hx g⁻¹,
          fun hx => by simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹N.Normal› _ hx g⟩
      · rw [mul_smul, mul_smul, inv_smul_eq_iff]
  refine ⟨up _, hup _ hNfam, fun Tf hTf hle => ?_⟩
  obtain ⟨hJ, hJmap⟩ := hdown Tf hTf
  set J := fun b : A => (Tf b.1).subgroupOf (stabilizer G a) with hJdef
  have hJle : ∀ b, J b ≤ T₁ b ⊓ (N ⊓ stabilizer (stabilizer G a) b) := by
    intro b x hx
    have hx' := hle b.1 b.2 hx
    simp only [up, dif_pos (show T.Adj a b.1 from b.2)] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    rwa [← show y = x from Subtype.ext hyx]
  obtain ⟨E₁, hE₁, hE₁'⟩ := hT₁' J hJ fun b => (hJle b).trans inf_le_left
  have hE₁J : IsFamily (stabilizer G a) fun b => E₁ b ⊓ J b :=
    ⟨fun b => inf_le_left.trans (hE₁.le_stabilizer b),
      fun b => Subgroup.relIndex_inf_ne_zero (hE₁.relIndex_ne_zero b) (hJ.relIndex_ne_zero b),
      fun g b x => by
        simp only [Subgroup.mem_inf, hE₁.mem_smul_iff g b x, hJ.mem_smul_iff g b x]⟩
  refine ⟨up _, hup _ hE₁J, fun E hE hEle => ?_⟩
  obtain ⟨hE', hEmap⟩ := hdown E hE
  set E' := fun b : A => (E b.1).subgroupOf (stabilizer G a) with hE'def
  have hE'le : ∀ b, E' b ≤ E₁ b ⊓ J b := by
    intro b x hx
    have hx' := hEle b.1 b.2 hx
    simp only [up, dif_pos (show T.Adj a b.1 from b.2)] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    rwa [← show y = x from Subtype.ext hyx]
  obtain ⟨U, hUn, hUf, hU⟩ := hE₁' E' hE' fun b => (hE'le b).trans inf_le_left
  refine ⟨U.map (Subgroup.subtype _), Subgroup.map_subtype_le _, ?_, ?_, fun b hb => ?_⟩
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    exact hUf.index_ne_zero
  · rintro h hh _ ⟨x, hx, rfl⟩
    exact ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, hUn.conj_mem x hx _, rfl⟩
  let b' : A := ⟨b, hb⟩
  have hrange : Y a b ⊆ Set.range (Subtype.val : W → V) := fun v hv =>
    ⟨⟨v, (hY a b hb).2.2.2.1 hv⟩, rfl⟩
  have hJN : J b' ≤ N := (hJle b').trans (inf_le_right.trans inf_le_left)
  have hcol : ∀ M, X'.IsColouring (C' b') (classColour X' (C' b') (J b') M) := fun M =>
    hN.isColouring_classColour hcore hJN M
  have hcolG : ∀ M, X.IsColouring (Y a b) (classColour X (Y a b) (Tf b) M) := by
    have h := (f.isColouring_iff (hY a b hb).2.1 hrange (J b')).2 hcol
    rwa [hJmap b'] at h
  have hker := f.map_coreKernel (hY a b hb).2.1 hrange (J b') (E' b')
    (by rw [hJmap b']; exact hcolG)
  rw [hJmap b', hEmap b'] at hker
  have hsub : coreKernel X (Y a b) (Tf b) (E b) ≤ E b := by
    rw [← hker, ← hEmap b']
    exact Subgroup.map_mono ((Subgroup.closure_le _).2
      (hN.kernelSet_subset hcore (hJ.le_stabilizer b') hJN ((hE'le b').trans inf_le_right)))
  rw [edgeKernel, if_pos hcolG, inf_eq_left.2 hsub, ← hker]
  have hU' := hU b'
  refine SetLike.ext fun g => ?_
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxb⟩
    exact ⟨x, hU'.le ⟨hx, Subtype.ext hxb⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have h := hU'.ge hx
    exact ⟨⟨x, h.1, rfl⟩, congrArg Subtype.val h.2⟩

include hstep hnext hstab hadj hloc hYsmul hY hCsmul hC hhyp hsep hacyl hexact in
/-- **Compatible families from cores.** -/
theorem exists_compatible_of_cores [Finite (orbitRel.Quotient G α)]
    {D : Set (α × Subgroup G)} (hD : D.Finite)
    (hDi : ∀ d ∈ D, d.2.relIndex (stabilizer G d.1) ≠ 0) :
    ∃ M : α → Subgroup G, (∀ a, M a ≤ stabilizer G a) ∧
      (∀ a, (M a).relIndex (stabilizer G a) ≠ 0) ∧
      (∀ (g : G) a, ∀ x ∈ M a, g * x * g⁻¹ ∈ M (g • a)) ∧
      (∀ a b, T.Adj a b → ∀ x ∈ M a, x • b = b → x ∈ M b) ∧ ∀ d ∈ D, M d.1 ≤ d.2 := by
  refine SimpleGraph.IsTree.exists_compatible_of_exact hadj (edgeKernel G X Y) ?_ ?_ ?_
    (exists_exact_node hstep hnext hstab hadj hloc hYsmul hY hCsmul hC hhyp hsep hacyl hexact)
    hD hDi
  · intro a b J E _
    simp only [edgeKernel]
    split_ifs
    · exact inf_le_right
    · exact bot_le
  · intro a b J E hab
    simp only [edgeKernel, (hY a b hab).1]
  · intro g a b J E hab
    refine map_conj_edgeKernel hstep g (hY _ _ (hadj g a b hab)).2.1 (fun v => ?_) J E
    refine ⟨fun h => ?_, hYsmul g a b hab v⟩
    simpa using hYsmul g⁻¹ _ _ (hadj g a b hab) _ h

end

end CubeComplex.ExactCover
