import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.AlgebraicGeometry.Group.Reductive
import Canon.Lemmas.AlgebraicGroup.DerivedSeries

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj

namespace AlgebraicGeometry.GroupScheme

section Field

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]

/-- Characterisation: the identity point lies in `G⁰`.
Catalogue: nt-def-identity-component. -/
theorem identityPoint_mem_identityComponent : identityPoint G ∈ identityComponent G :=
  mem_connectedComponent

/-- Characterisation: a connected group scheme is its own identity component, `G⁰ = G`.
Catalogue: nt-def-identity-component. -/
theorem identityComponent_eq_univ [ConnectedSpace G.left] : identityComponent G = Set.univ :=
  PreconnectedSpace.connectedComponent_eq_univ _

/-- Characterisation: `G⁰` is connected and closed in `G`.
Catalogue: nt-def-identity-component. -/
theorem isConnected_isClosed_identityComponent :
    _root_.IsConnected (identityComponent G) ∧ IsClosed (identityComponent G) :=
  ⟨isConnected_connectedComponent, isClosed_connectedComponent⟩

/-- Degenerate: the trivial group scheme `Spec k` is its own identity component.
Catalogue: nt-def-identity-component. -/
theorem identityComponent_unit : identityComponent (𝟙_ (Over (Spec (.of k)))) = Set.univ :=
  @identityComponent_eq_univ k _ _ _ (inferInstanceAs (ConnectedSpace (Spec (.of k))))

/-- Agreement: `G⁰` is the library's `Scheme.identityComponent` (the notation
nt-not-identity-component-notations-g-and-g-and-g).
Catalogue: nt-def-identity-component. -/
theorem identityComponent_eq_scheme_identityComponent :
    identityComponent G = Scheme.identityComponent G :=
  rfl

/-- An identity morphism of schemes is fppf. -/
private theorem fppfId (X : Scheme.{u}) : Fppf (𝟙 X) :=
  @Fppf.mk _ _ _ inferInstance inferInstance inferInstance

end Field

variable {S : Scheme.{u}}

/-- Degenerate: the centralizer of the trivial subgroup is everything, `C_G(1) = G`.
Catalogue: nt-def-centralizer-normalizer. -/
theorem centralizer_unit_eq_top (G : Over S) [GrpObj G] : centralizer η[G] = ⊤ :=
  top_le_iff.mp fun T g _ T' f h => by
    rw [show h ≫ η[G] = 1 by rw [Hom.one_def, toUnit_unique h (toUnit T')]]
    exact Commute.one_right _

/-- Characterisation: `C_G(H)(T)` is closed under products.
Catalogue: nt-def-centralizer-normalizer. -/
theorem mul_mem_centralizer {H G : Over S} [GrpObj G] (i : H ⟶ G) {T : (Over S)ᵒᵖ}
    {a b : T.unop ⟶ G} (ha : a ∈ (centralizer i).obj T) (hb : b ∈ (centralizer i).obj T) :
    a * b ∈ (centralizer i).obj T := fun T' f h => by
  rw [MonObj.comp_mul]
  exact (ha f h).mul_left (hb f h)

/-- Characterisation: `C_G(H) ⊆ N_G(H)`.
Catalogue: nt-def-centralizer-normalizer. -/
theorem centralizer_le_normalizer {H G : Over S} [GrpObj G] (i : H ⟶ G) :
    centralizer i ≤ normalizer i := fun T g hg T' f h =>
  ⟨h, by rw [(hg f h).eq, mul_inv_cancel_right]⟩

/-- Characterisation: a subgroup normalizes itself, `H(T) ⊆ N_G(H)(T)`.
Catalogue: nt-def-centralizer-normalizer. -/
theorem comp_mem_normalizer {H G : Over S} [GrpObj H] [GrpObj G] (i : H ⟶ G) [IsMonHom i]
    (T : (Over S)ᵒᵖ) (h₀ : T.unop ⟶ H) : h₀ ≫ i ∈ (normalizer i).obj T := fun T' f h =>
  ⟨(f ≫ h₀) * h * (f ≫ h₀)⁻¹, by
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]⟩

/-- Characterisation: a point of `Z(G)(T)` commutes with every point of `G(T)`.
Catalogue: nt-def-center-of-a-group-scheme. -/
theorem commute_of_mem_center {G : Over S} [GrpObj G] {T : (Over S)ᵒᵖ} {g : T.unop ⟶ G}
    (hg : g ∈ (center G).obj T) (x : T.unop ⟶ G) : Commute g x := by
  simpa using hg (𝟙 _) x

/-- Characterisation: `Z(G) ⊆ C_G(H)` for every `H ⟶ G`.
Catalogue: nt-def-center-of-a-group-scheme. -/
theorem center_le_centralizer {H G : Over S} [GrpObj G] (i : H ⟶ G) :
    center G ≤ centralizer i := fun T g hg T' f h => by
  simpa using hg f (h ≫ i)

/-- Degenerate: a commutative group scheme is its own center.
Catalogue: nt-def-center-of-a-group-scheme. -/
theorem center_eq_top_of_comm (G : Over S) [GrpObj G] [IsCommMonObj G] : center G = ⊤ :=
  top_le_iff.mp fun _ _ _ _ _ _ => Commute.all _ _

/-- `G` as a closed subgroup of itself. -/
def ClosedSubgroup.whole (G : Over S) [GrpObj G] : ClosedSubgroup G where
  X := G
  incl := 𝟙 G
  isClosedImmersion := by rw [Over.id_left]; infer_instance

/-- Every `T`-point of `G` lies in `G(T)` for `G` as a closed subgroup of itself. -/
theorem ClosedSubgroup.whole_points (G : Over S) [GrpObj G] (T : Over S) :
    (ClosedSubgroup.whole G).points T = ⊤ :=
  eq_top_iff.mpr fun x _ => ⟨x, Category.comp_id x⟩

/-- Degenerate: the trivial group scheme has the composition series `1 = G_0 = G` of length `0`.
Catalogue: nt-def-composition-series. -/
theorem nonempty_compositionSeries_unit :
    Nonempty (CompositionSeries (𝟙_ (Over S))) :=
  ⟨{ toRelSeries := RelSeries.singleton _ (ClosedSubgroup.whole _)
     head_points := fun _ => eq_bot_iff.mpr fun _ _ =>
       Subgroup.mem_bot.mpr (toUnit_unique _ _)
     last_points := ClosedSubgroup.whole_points _ }⟩

/-- Non-instance: a composition series of length `0` exists only for the trivial group scheme.
Catalogue: nt-def-composition-series. -/
theorem CompositionSeries.eq_one_of_length_eq_zero {G : Over S} [GrpObj G]
    (s : CompositionSeries G) (h : s.length = 0) (T : Over S) (g : T ⟶ G) : g = 1 := by
  have e : s.toRelSeries.head = s.toRelSeries.last :=
    congrArg s.toFun (Fin.ext (by simp [h]))
  have hg : g ∈ s.toRelSeries.head.points T := by rw [e, s.last_points]; trivial
  rwa [s.head_points, Subgroup.mem_bot] at hg

/-- Characterisation: the terms increase, `G_i(T) ≤ G_{i+1}(T)`.
Catalogue: nt-def-composition-series. -/
theorem CompositionSeries.points_le_succ {G : Over S} [GrpObj G] (s : CompositionSeries G)
    (i : Fin s.length) (T : Over S) :
    (s.toFun i.castSucc).points T ≤ (s.toFun i.succ).points T :=
  (s.step i).1 T

/-- The unit subgroup `1 ⟶ G` of a separated group scheme (the unit section is then a
closed immersion). -/
noncomputable def ClosedSubgroup.unit (G : Over S) [GrpObj G] [IsSeparated G.hom] :
    ClosedSubgroup G where
  X := 𝟙_ (Over S)
  incl := η[G]
  isClosedImmersion := by
    have : IsClosedImmersion (η[G].left ≫ G.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsClosedImmersion (𝟙 S))
    exact IsClosedImmersion.of_comp _ G.hom

/-- The `T`-points of the unit subgroup are `{1}`. -/
theorem ClosedSubgroup.unit_points (G : Over S) [GrpObj G] [IsSeparated G.hom] (T : Over S) :
    (ClosedSubgroup.unit G).points T = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨y, hy⟩ => Subgroup.mem_bot.mpr (by
    rw [← hy, Hom.one_def, toUnit_unique y (toUnit T)]; rfl)

/-- The composition series `1 ◁ G` of length `1` of a separated group scheme. -/
noncomputable def CompositionSeries.unitWhole (G : Over S) [GrpObj G] [IsSeparated G.hom] :
    CompositionSeries G where
  length := 1
  toFun := ![ClosedSubgroup.unit G, ClosedSubgroup.whole G]
  step i := by
    fin_cases i
    refine ⟨fun T => ?_, fun T => ?_⟩
    · exact (ClosedSubgroup.unit_points G T).trans_le bot_le
    · show ((ClosedSubgroup.unit G).points T).subgroupOf _ |>.Normal
      rw [ClosedSubgroup.unit_points, Subgroup.bot_subgroupOf]
      infer_instance
  head_points T := by exact ClosedSubgroup.unit_points G T
  last_points T := by exact ClosedSubgroup.whole_points G T

/-- `1 --η--> G --id--> G` is exact, i.e. `G/1 = G`. -/
theorem isExtension_unit_id {G : Over S} [GrpObj G] (f : 𝟙_ (Over S) ⟶ G) [IsMonHom f]
    (hf : f = η[G]) : IsExtension f (𝟙 G) := by
  subst hf
  refine ⟨?_, ⟨⟨pullback.snd _ _, ?_, ?_⟩⟩, fun T c => ⟨T, 𝟙 T, c, fppfId T.left, ?_⟩⟩
  · rw [Category.comp_id, Hom.one_def, toUnit_unique (toUnit _) (𝟙 (𝟙_ (Over S))),
      Category.id_comp]
  · rw [pullback.lift_snd]
    exact toUnit_unique _ _
  · refine pullback.hom_ext ?_ (toUnit_unique _ _)
    rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    exact (pullback.condition (f := 𝟙 G) (g := η[G])).symm.trans (Category.comp_id _)
  · rw [Category.id_comp, Category.comp_id]

/-- Instance: in the series `1 ◁ G` of a separated group scheme, the successive quotient
`G_1/G_0 = G/1` is `G` itself, via the identity.
Catalogue: nt-def-composition-series. -/
theorem isSuccessiveQuotient_unitWhole (G : Over S) [GrpObj G] [IsSeparated G.hom] :
    (CompositionSeries.unitWhole G).IsSuccessiveQuotient ⟨0, Nat.one_pos⟩ (𝟙 _) :=
  let h := ((CompositionSeries.unitWhole G).step ⟨0, Nat.one_pos⟩).1
  ⟨h, @isExtension_unit_id _ G _ (ClosedSubgroup.inclOfLE h) (ClosedSubgroup.isMonHom_inclOfLE h)
    ((Category.comp_id _).symm.trans (ClosedSubgroup.inclOfLE_comp h))⟩

/-- Characterisation: the kernel of a successive quotient map `q : G_{i+1} ⟶ G_{i+1}/G_i` is
`G_i`: a point of `G_{i+1}(T)` killed by `q` lies in `G_i(T)`.
Catalogue: nt-def-composition-series. -/
theorem CompositionSeries.IsSuccessiveQuotient.mem_points {G : Over S} [GrpObj G]
    {s : CompositionSeries G} {i : Fin s.length} {Q : Over S} [GrpObj Q]
    {q : (s.toFun i.succ).X ⟶ Q} [IsMonHom q] (h : s.IsSuccessiveQuotient i q) {T : Over S}
    (y : T ⟶ (s.toFun i.succ).X) (hy : y ≫ q = 1) :
    y ≫ (s.toFun i.succ).incl ∈ (s.toFun i.castSucc).points T := by
  obtain ⟨hle, h⟩ := h
  have := h.isIso_lift
  refine ⟨pullback.lift y (toUnit T) (hy.trans Hom.one_def) ≫
    inv (pullback.lift (ClosedSubgroup.inclOfLE hle) (toUnit _) _), ?_⟩
  have e : inv (pullback.lift (ClosedSubgroup.inclOfLE hle) (toUnit _)
      (h.comp_eq_one.trans Hom.one_def)) ≫ ClosedSubgroup.inclOfLE hle = pullback.fst _ _ := by
    rw [IsIso.inv_comp_eq, pullback.lift_fst]
  change (_ ≫ _) ≫ (s.toFun i.castSucc).incl = _
  rw [← ClosedSubgroup.inclOfLE_comp hle, Category.assoc, ← Category.assoc (inv _), e,
    pullback.lift_fst_assoc]

section Perfect

variable {k : Type u} [Field k] [PerfectField k] {G : Over (Spec (.of k))} [GrpObj G]

/-- Characterisation: the affine part is unique as a subgroup (two are mutually contained).
Catalogue: nt-con-affine-part-of-an-algebraic-group. -/
theorem ClosedSubgroup.IsAffinePart.le_antisymm {H H' : ClosedSubgroup G} (h : H.IsAffinePart)
    (h' : H'.IsAffinePart) : H ≤ H' ∧ H' ≤ H :=
  ⟨h'.2.2.2 H h.2.2.1, h.2.2.2 H' h'.2.2.1⟩

/-- Characterisation: the affine part is affine.
Catalogue: nt-con-affine-part-of-an-algebraic-group. -/
theorem ClosedSubgroup.IsAffinePart.isAffine {H : ClosedSubgroup G} (h : H.IsAffinePart) :
    IsAffine H.X.left :=
  h.2.2.1.2.2

/-- Degenerate: a smooth connected affine algebraic group is its own affine part.
Catalogue: nt-con-affine-part-of-an-algebraic-group. -/
theorem ClosedSubgroup.isAffinePart_whole [Smooth G.hom] [QuasiCompact G.hom]
    [ConnectedSpace G.left] [IsAffine G.left] : (ClosedSubgroup.whole G).IsAffinePart :=
  ⟨inferInstance, inferInstance,
    ⟨(inferInstance : Smooth G.hom), (inferInstance : ConnectedSpace G.left),
      (inferInstance : IsAffine G.left)⟩,
    fun _ _ T => (ClosedSubgroup.whole_points G T).symm ▸ le_top⟩

end Perfect

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.AffineGroupScheme

section Examples

open AlgebraicGeometry.AffineGroupScheme.Example

variable (K : Type u) [Field K]

/-- Instance: the additive group `𝔾_a` is solvable: it is smooth and commutative, so the second
term of its derived series `𝔾_a ▷ 1 ▷ 1 ▷ ⋯` is trivial. -/
theorem isSolvable_additiveGroup : IsSolvable (additiveGroup K) :=
  isSolvable_of_comm (ReductiveExample.isSmooth_additiveGroup K)
    fun R g h => mul_comm (G := Multiplicative R) g h

/-- Degenerate: the trivial group is solvable. -/
theorem isSolvable_trivialGroup : IsSolvable (trivialGroup K) :=
  isSolvable_of_comm (isSmooth_trivialGroup K) fun _ _ _ => Subsingleton.elim (α := PUnit) _ _

end Examples

end AlgebraicGeometry.AffineGroupScheme
