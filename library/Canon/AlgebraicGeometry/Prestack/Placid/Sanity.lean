import Canon.AlgebraicGeometry.Prestack.Placid
import Canon.HT.Witnesses.AlgebraicGeometry.Stack.Artin.Truncated
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.Topology.Order.UpperLowerSetTopology

universe u

open CategoryTheory Limits AlgebraicGeometry PowerSeries
open scoped Pointwise

namespace AlgebraicGeometry.PlacidSanity

/-- The system `n ↦ ℚ[[t]]/(t^n)` of the complete topological algebra `ℚ[[t]]`. -/
noncomputable def truncSys : ℕᵒᵖ ⥤ CommAlgCat.{0} ℚ where
  obj n := CommAlgCat.of ℚ (ℚ⟦X⟧ ⧸ Ideal.span {(X : ℚ⟦X⟧) ^ n.unop})
  map {m n} f := CommAlgCat.ofHom (Ideal.Quotient.factorₐ ℚ
    (I := Ideal.span {(X : ℚ⟦X⟧) ^ m.unop}) (J := Ideal.span {(X : ℚ⟦X⟧) ^ n.unop})
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (X : ℚ⟦X⟧) (leOfHom f.unop))))
  map_id _ := CommAlgCat.hom_ext <| Ideal.Quotient.algHom_ext ℚ <| AlgHom.ext fun _ => rfl
  map_comp _ _ := CommAlgCat.hom_ext <| Ideal.Quotient.algHom_ext ℚ <| AlgHom.ext fun _ => rfl

/-- The truncations `ℚ[[t]]/(t^n)` form a pro-algebra (the source's example). -/
theorem isProAlgebraSystem_truncSys : IsProAlgebraSystem truncSys :=
  ⟨inferInstance, ⟨0⟩, fun _ _ h => Ideal.Quotient.factor_surjective
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (X : ℚ⟦X⟧) h))⟩

/-- The constant system `ℚ[[t]]` with transition maps `f ↦ f(0)`, not surjective. -/
noncomputable abbrev badSys : ℕᵒᵖ ⥤ CommAlgCat.{0} ℚ :=
  Functor.ofOpSequence (X := fun _ => CommAlgCat.of ℚ ℚ⟦X⟧)
    fun _ => CommAlgCat.ofHom (rescale (0 : ℚ)).toRatAlgHom

/-- The pro-algebra `ℚ[[t]] = lim_n ℚ[[t]]/(t^n)`: the complete topological algebra `ℚ[[t]]`
with its open ideals `(t^n)`, the source's example (beilinson-drinfeld-hitchin, Example 7.11.2(i)).
Catalogue: rt-def-pro-algebra. -/
noncomputable def truncProAlgebra : ProAlgebra ℚ where
  ι := ℕ
  sys := truncSys
  isProAlgebraSystem := isProAlgebraSystem_truncSys

/-- A system with a non-surjective transition map is not a pro-algebra presentation. -/
theorem not_isProAlgebraSystem_badSys : ¬ IsProAlgebraSystem badSys := by
  rintro ⟨-, -, h⟩
  obtain ⟨g, hg⟩ := h (Nat.le_add_right 0 1) (X : ℚ⟦X⟧)
  rw [Functor.ofOpSequence_map_homOfLE_succ] at hg
  obtain ⟨g, h1⟩ : ∃ g' : ℚ⟦X⟧, rescale (0 : ℚ) g' = X := ⟨g, hg⟩
  rw [rescale_zero, RingHom.comp_apply] at h1
  have := congrArg (coeff 1) h1
  rw [coeff_C, coeff_one_X] at this
  simp at this

/-- A system over an empty index preorder (for instance `Fin 0`) is not a pro-algebra system:
the empty index set is excluded. -/
theorem not_isProAlgebraSystem_of_isEmpty {k ι : Type u} [CommRing k] [Preorder ι] [IsEmpty ι]
    (F : ιᵒᵖ ⥤ CommAlgCat.{u} k) : ¬ IsProAlgebraSystem F :=
  fun h => h.2.1.elim isEmptyElim

/-- A one-point index type whose only category structure is that of its preorder (`PUnit` also
carries the category structure of `Discrete`). -/
inductive Pt : Type u
  | pt

instance : Preorder Pt.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

instance : IsDirected Pt.{u} (· ≤ ·) := ⟨fun _ _ => ⟨.pt, trivial, trivial⟩⟩

instance : Nonempty Pt.{u} := ⟨.pt⟩

/-- The one-point presentation of a commutative `k`-algebra `R`. -/
def constProAlgebra {k : Type u} [CommRing k] (R : CommAlgCat.{u} k) : ProAlgebra k where
  ι := Pt.{u}
  sys := (Functor.const _).obj R
  isProAlgebraSystem := ⟨inferInstance, ⟨.pt⟩, fun _ _ _ => Function.bijective_id.2⟩

/-- The one-point presentation of `R` presents the constant pro-object `R`:
`toPro ≅ op (Ind.yoneda.obj (op R))`. -/
theorem constProAlgebra_toPro {k : Type u} [CommRing k] (R : CommAlgCat.{u} k) :
    Nonempty ((constProAlgebra R).toPro ≅ Opposite.op (Ind.yoneda.obj (Opposite.op R))) := by
  refine ⟨(Iso.op ?_).symm⟩
  dsimp only [ProAlgebra.toPro, constProAlgebra]
  have : IsConnected Pt.{u} := IsFiltered.isConnected _
  exact HasColimit.isoOfNatIso (F := ((Functor.const Pt.{u}ᵒᵖ).obj R).rightOp ⋙ Ind.yoneda)
      (G := (Functor.const Pt.{u}).obj (Ind.yoneda.obj (Opposite.op R)))
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
        simp only [Functor.comp_map, Functor.rightOp_map, Functor.const_obj_map, Iso.refl_hom,
          Category.comp_id, Category.id_comp]
        exact Ind.yoneda.map_id _) ≪≫
    colimit.isoColimitCocone ⟨_, isColimitConstCocone Pt.{u} _⟩

/-- Reindexing a presentation along a final functor `e` gives an isomorphic pro-object. -/
theorem toPro_reindex {k : Type u} [CommRing k] (A : ProAlgebra k) {ι' : Type u} [Preorder ι']
    (e : ι' ⥤ A.ι) [e.Final] (h : IsProAlgebraSystem (e.op ⋙ A.sys)) :
    Nonempty (A.toPro ≅ (⟨ι', e.op ⋙ A.sys, h⟩ : ProAlgebra k).toPro) := by
  have := A.isProAlgebraSystem.1
  have := A.isProAlgebraSystem.2.1
  refine ⟨Iso.op ?_⟩
  exact HasColimit.isoOfNatIso (G := e ⋙ A.sys.rightOp ⋙ Ind.yoneda)
      (NatIso.ofComponents (fun _ => Iso.refl _)) ≪≫
    Functor.Final.colimitIso e (A.sys.rightOp ⋙ Ind.yoneda)

/-- `n ↦ 2 n` as a functor `ℕ ⥤ ℕ`. -/
def double : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n : ℕ => 2 * n) fun _ _ h => Nat.mul_le_mul_left 2 h

instance final_double : double.Final :=
  Functor.final_of_exists_of_isFiltered _ (fun n => ⟨n, ⟨homOfLE (show n ≤ 2 * n by omega)⟩⟩)
    fun {_ c} _ _ => ⟨c, 𝟙 _, Subsingleton.elim _ _⟩

/-- The even truncations `n ↦ ℚ[[t]]/(t^{2n})` form a pro-algebra system. -/
theorem isProAlgebraSystem_truncSys_double : IsProAlgebraSystem (double.op ⋙ truncSys) :=
  ⟨inferInstance, ⟨0⟩, fun a b _ => isProAlgebraSystem_truncSys.2.2
    (show 2 * a ≤ 2 * b by omega)⟩

/-- `lim_n ℚ[[t]]/(t^n)` and `lim_n ℚ[[t]]/(t^{2n})` are the same pro-algebra: their `toPro` are
isomorphic (reindexing along the final functor `n ↦ 2 n`). -/
theorem truncProAlgebra_toPro_double :
    Nonempty (truncProAlgebra.toPro ≅
      (⟨ℕ, double.op ⋙ truncSys, isProAlgebraSystem_truncSys_double⟩ : ProAlgebra ℚ).toPro) :=
  @toPro_reindex _ _ truncProAlgebra ℕ _ double final_double isProAlgebraSystem_truncSys_double

/-- A scheme of finite type over `S` is placid (one-term presentation). -/
theorem isPlacid_of_finiteType {S X : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    [QuasiCompact f] : IsPlacid f := by
  have : IsConnected (Discrete PUnit.{u + 1}) := IsCofiltered.isConnected _
  exact ⟨{ ι := Discrete PUnit.{u + 1}
           D := (Functor.const _).obj X
           toBase := (Functor.const _).map f
           isPlacidSystem := ⟨inferInstance, fun _ => ⟨‹LocallyOfFiniteType f›, ‹QuasiCompact f›⟩,
             fun _ _ _ => ⟨inferInstanceAs (Smooth (𝟙 X)), inferInstanceAs (IsAffineHom (𝟙 X))⟩⟩
           cone := constCone _ X
           isLimit := isLimitConstCone _ X
           iso := Iso.refl _
           comm := fun _ => (Category.id_comp _).trans (Category.id_comp _) }⟩

/-- The transition maps of a placid system are flat. -/
theorem flat_of_isPlacidSystem {S : Scheme.{u}} {ι : Type u} [SmallCategory ι]
    {D : ι ⥤ Scheme.{u}} {p : D ⟶ (Functor.const ι).obj S} (h : IsPlacidSystem D p)
    {i j : ι} (f : i ⟶ j) : Flat (D.map f) :=
  have := (h.2.2 f).1; inferInstance

/-- Over a quasi-compact base, every term of a placid system is quasi-compact. -/
theorem compactSpace_of_isPlacidSystem {S : Scheme.{u}} [CompactSpace S] {ι : Type u}
    [SmallCategory ι] {D : ι ⥤ Scheme.{u}} {p : D ⟶ (Functor.const ι).obj S}
    (h : IsPlacidSystem D p) (i : ι) : CompactSpace (D.obj i) :=
  have := (h.2.1 i).2; QuasiCompact.compactSpace_of_compactSpace (Y := S) (p.app i)

/-- The empty diagram is not a placid system. -/
theorem not_isPlacidSystem_empty (S : Scheme.{u}) (D : Discrete PEmpty.{u + 1} ⥤ Scheme.{u})
    (p : D ⟶ (Functor.const _).obj S) : ¬ IsPlacidSystem D p :=
  fun h => h.1.nonempty.elim fun i => i.as.elim

/-- The whole of `S` is very dense over `S`. -/
theorem isVeryDenseOpen_top (S : Scheme.{u}) : IsVeryDenseOpen (𝟙 S) ⊤ := by
  refine ⟨?_, ?_⟩ <;> rw [Category.comp_id]
  · infer_instance
  · exact ⟨fun x => ⟨⟨x, trivial⟩, by simp⟩⟩

/-- The empty open is not very dense over a nonempty base. -/
theorem not_isVeryDenseOpen_bot {X S : Scheme.{u}} (f : X ⟶ S) [Nonempty S] :
    ¬ IsVeryDenseOpen f ⊥ := by
  rintro ⟨-, ⟨h⟩⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨⟨x, hx⟩, -⟩ := h s
  simp at hx

/-- The stabilizer dimension `d` at the one point of `Spec ℂ` (`d = 0`) or `B𝔾_m` (`d = 1`). -/
def pointDim (d : ℕ) : PUnit.{1} → WithBot ℕ∞ := fun _ => d

/-- A point with finite automorphism groups (`Spec ℂ`) is very good. -/
theorem pointStack_zero_isVeryGood : IsVeryGoodLevels (pointDim 0) := fun n hn =>
  (ENat.natCast_lt_top n).trans_le (le_iInf₂ fun _ (hy : ((0 : ℕ) : WithBot ℕ∞) = n) =>
    (hn.ne (by exact_mod_cast hy)).elim)

/-- A point with a one-dimensional stabilizer (`B𝔾_m`) is not very good. -/
theorem pointStack_one_not_isVeryGood : ¬ IsVeryGoodLevels (pointDim 1) := fun h => by
  have h0 : pointCodim {y | pointDim 1 y = (1 : ℕ)} ≤ 0 := by
    have hmax : IsMax (Specialization.toEquiv PUnit.unit.{1}) :=
      fun y _ => le_of_eq (Subsingleton.elim (α := PUnit.{1}) y _)
    unfold pointCodim
    exact le_trans (biInf_le _ (show PUnit.unit ∈ {y | pointDim 1 y = (1 : ℕ)} from rfl))
      (Order.coheight_eq_zero.mpr hmax).le
  exact not_lt_zero ((h 1 one_pos).trans_le h0)

/-- The two points of the Sierpiński space: generic and closed. -/
inductive SierpPt
  | gen
  | closed

/-- The Sierpiński topology: `{gen}` is the one nontrivial open set. -/
instance : TopologicalSpace SierpPt := TopologicalSpace.generateFrom {{SierpPt.gen}}

/-- `dim G_y`: `0` at the generic point, `1` at the closed point. These are the points of the
quotient stack `[𝔸¹/𝔾_m]`: the open orbit `𝔾_m` (trivial stabilizer) specialising to the origin
(stabilizer `𝔾_m`), a codimension-one locus with one-dimensional stabilizers. -/
def SierpPt.dim : SierpPt → WithBot ℕ∞
  | .gen => (0 : ℕ)
  | .closed => (1 : ℕ)

/-- Codimension equal to the stabilizer dimension is good but not very good. -/
theorem sierpinskiStack_not_isVeryGood : ¬ IsVeryGoodLevels SierpPt.dim := fun h => by
  have hc : pointCodim {y | SierpPt.dim y = (1 : ℕ)} ≤ (1 : ℕ) := by
    unfold pointCodim
    refine le_trans (biInf_le _
      (show SierpPt.closed ∈ {y | SierpPt.dim y = (1 : ℕ)} from rfl)) ?_
    rw [Order.coheight_le_coe_iff]
    intro y hy
    obtain ⟨b, rfl⟩ := Specialization.toEquiv.surjective y
    cases b
    · have hmax : IsMax (Specialization.toEquiv SierpPt.gen) := by
        intro z hz
        obtain ⟨c, rfl⟩ := Specialization.toEquiv.surjective z
        cases c
        · exact le_rfl
        · have hz' : SierpPt.closed ⤳ SierpPt.gen := Specialization.toEquiv_le_toEquiv.mp hz
          exact absurd (hz'.mem_open (s := ({SierpPt.gen} : Set SierpPt))
            (TopologicalSpace.isOpen_generateFrom_of_mem rfl) rfl :
              SierpPt.closed = SierpPt.gen) nofun
      exact lt_of_eq_of_lt (Order.coheight_eq_zero.mpr hmax) (Nat.cast_pos.mpr one_pos)
    · exact absurd hy (lt_irrefl _)
  exact absurd (h 1 one_pos) (not_lt.mpr hc)

open Topology in
/-- The chain of generizations origin ⤳ line ⤳ generic point in `|[𝔸²/𝔾_m]|` (`𝔾_m` scaling
`𝔸²`): `0` is the origin, `1` the orbit `L ∖ 0` of a line `L` through it, `2` the generic
point, with the subspace topology (its closed sets are the lower sets of `0 < 1 < 2`). -/
abbrev A2GmPt := WithUpperSet (Fin 3)

open Topology in
/-- `dim G_y` on `A2GmPt`: `1` at the origin (stabilizer `𝔾_m`), `0` elsewhere. -/
def a2GmDim (y : A2GmPt) : WithBot ℕ∞ := if WithUpperSet.ofUpperSet y = 0 then (1 : ℕ) else (0 : ℕ)

open Topology in
/-- The origin of `[𝔸²/𝔾_m]` has codimension `2`: the chain origin ⤳ line ⤳ generic point. -/
theorem two_le_coheight_a2GmPt_origin :
    2 ≤ Order.coheight (Specialization.toEquiv (WithUpperSet.toUpperSet (0 : Fin 3))) := by
  have hlt : ∀ a b : Fin 3, a < b → Specialization.toEquiv (WithUpperSet.toUpperSet a) <
      Specialization.toEquiv (WithUpperSet.toUpperSet b) := fun a b hab => by
    rw [lt_iff_le_not_ge, Specialization.toEquiv_le_toEquiv, Specialization.toEquiv_le_toEquiv,
      WithUpperSet.toUpperSet_specializes_toUpperSet,
      WithUpperSet.toUpperSet_specializes_toUpperSet]
    exact ⟨hab.le, not_le.mpr hab⟩
  have h1 := Order.coheight_add_one_le (hlt 1 2 (by decide))
  have h0 := Order.coheight_add_one_le (hlt 0 1 (by decide))
  have h2 : (1 : ℕ∞) ≤ Order.coheight
      (Specialization.toEquiv (WithUpperSet.toUpperSet (1 : Fin 3))) := le_add_self.trans h1
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ _ := by gcongr
    _ ≤ _ := h0

open Topology in
/-- The points of `[𝔸²/𝔾_m]` are very good with a positive-dimensional stabilizer: the locus
`dim G = 1` is the origin, of codimension `2 > 1` (so very good is not Deligne–Mumford). -/
theorem a2GmPt_isVeryGood : IsVeryGoodLevels a2GmDim := fun n hn => by
  refine lt_of_lt_of_le (b := (n : ℕ∞) + 1) (by exact_mod_cast Nat.lt_succ_self n)
    (le_iInf₂ fun y (hy : a2GmDim y = n) => ?_)
  obtain ⟨i, rfl⟩ := WithUpperSet.toUpperSet.surjective y
  by_cases hi : i = 0
  · subst hi
    have hn1 : n = 1 := by
      have h1 : ((1 : ℕ) : WithBot ℕ∞) = n := by
        rw [← hy, a2GmDim, WithUpperSet.ofUpperSet_toUpperSet, if_pos rfl]
      exact_mod_cast h1.symm
    subst hn1
    exact two_le_coheight_a2GmPt_origin
  · have h0 : ((0 : ℕ) : WithBot ℕ∞) = n := by
      rw [← hy, a2GmDim, WithUpperSet.ofUpperSet_toUpperSet, if_neg hi]
    have : n = 0 := by exact_mod_cast h0.symm
    omega

/-- An Artin stack all of whose stabilizers are zero-dimensional (Deligne–Mumford) is very good;
`ArtinStack.IsVeryGood` reads the inequality on `x ↦ dim G_x` of the atlas. -/
theorem artinStack_isVeryGood_of_stabDim_eq_zero {S : Scheme.{u}} (𝒳 : ArtinStack S)
    (h : ∀ x, 𝒳.stabDim x = (0 : ℕ)) : 𝒳.IsVeryGood := fun n hn =>
  (ENat.natCast_lt_top n).trans_le (le_iInf₂ fun x (hx : 𝒳.stabDim x = n) =>
    (hn.ne (by exact_mod_cast (h x).symm.trans hx)).elim)

/-- The trivial groupoid `X ⇉ X` of an `S`-scheme `p : X ⟶ S` (source, target, unit and inverse
the identity), the presentation of the scheme `X` as an Artin stack. -/
noncomputable def ofScheme {S X : Scheme.{u}} (p : X ⟶ S) : ArtinStack S where
  obj := X
  arr := X
  toBase := p
  src := 𝟙 X
  tgt := 𝟙 X
  unit := 𝟙 X
  inv := 𝟙 X
  comp := pullback.fst (𝟙 X) (𝟙 X)
  src_toBase := rfl
  unit_src := Category.id_comp _
  unit_tgt := Category.id_comp _
  inv_src := Category.id_comp _
  inv_tgt := Category.id_comp _
  comp_src := pullback.condition
  comp_tgt := rfl
  unit_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _)
  comp_unit := pullback.lift_fst _ _ _
  inv_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  comp_inv := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  assoc := (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  smooth_src := inferInstance
  smooth_tgt := inferInstance

/-- A scheme, as the trivial groupoid `X ⇉ X`, has zero-dimensional stabilizers: the fibre of
`(tgt, src) = Δ : X → X ×_S X` over `Δ(x)` is one point. -/
theorem stabDim_ofScheme {S X : Scheme.{u}} (p : X ⟶ S) (x : X) :
    (ofScheme p).stabDim x = 0 := by
  set g : X ⟶ pullback p p := pullback.lift (𝟙 X) (𝟙 X) (by rfl) with hg
  have hinj : Function.Injective g := by
    intro a b hab
    have h := congrArg (pullback.fst p p : pullback p p ⟶ X) hab
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst] at h
    exact h
  have hdiag : pullback.diagonal p = g := rfl
  change topologicalKrullDim (g.fiber (pullback.diagonal p x)) = 0
  rw [hdiag, (g.fiberHomeo (g x)).isHomeomorph.topologicalKrullDim_eq]
  have : Subsingleton (g ⁻¹' {g x}) :=
    ⟨fun a b => Subtype.ext ((hinj a.2).trans (hinj b.2).symm)⟩
  have : Nonempty (g ⁻¹' {g x}) := ⟨⟨x, rfl⟩⟩
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
  have : Nonempty (TopologicalSpace.IrreducibleCloseds (g ⁻¹' {g x})) :=
    ⟨⟨closure {⟨x, rfl⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- Every scheme is very good, read through `stabDim` of its trivial groupoid. -/
theorem ofScheme_isVeryGood {S X : Scheme.{u}} (p : X ⟶ S) : (ofScheme p).IsVeryGood :=
  artinStack_isVeryGood_of_stabDim_eq_zero _ fun x => stabDim_ofScheme p x

section BGm

open LaurentPolynomial HT.Witnesses.AlgebraicGeometry.Stack.Artin.Truncated

variable (K : Type u) [Field K]

/-- The multiplicative group `𝔾_m = Spec K[T, T⁻¹]` over a field `K` (the Hopf algebra
`K[ℤ]`, `T ↦ T ⊗ T`). -/
noncomputable abbrev gmField : Over (Spec (CommRingCat.of K)) :=
  (Spec (CommRingCat.of K[T;T⁻¹])).asOver (Spec (CommRingCat.of K))

/-- `𝔾_m → Spec K` is smooth. -/
theorem smooth_gmField : Smooth (gmField K).hom := by
  have : Algebra.Smooth K (Polynomial K) := {}
  have : IsScalarTower K (Polynomial K) K[T;T⁻¹] :=
    IsScalarTower.of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
  have : Algebra.Smooth (Polynomial K) K[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial K)
  have : Algebra.Smooth K K[T;T⁻¹] := Algebra.Smooth.comp K (Polynomial K) K[T;T⁻¹]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap K K[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact this

/-- The classifying stack `B𝔾_m = [Spec K / 𝔾_m]` over a field, presented by the groupoid
`𝔾_m ⇉ Spec K` (non-identity arrows: the whole group). -/
noncomputable def bGmField : ArtinStack (Spec (CommRingCat.of K)) :=
  classifying (gmField K) (smooth_gmField K)

/-- `K[T, T⁻¹]` is not a field: `T - 1` is not a unit. -/
theorem not_isField_laurent : ¬ IsField K[T;T⁻¹] := fun h => by
  have hne : (T 1 - 1 : K[T;T⁻¹]) ≠ 0 := by
    have e : Polynomial.toLaurent (Polynomial.X - Polynomial.C 1 : Polynomial K) = T 1 - 1 := by
      rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one]
    rw [← e, ← map_zero Polynomial.toLaurent]
    exact fun h' => Polynomial.X_sub_C_ne_zero (1 : K) (Polynomial.toLaurent_injective h')
  obtain ⟨v, hv⟩ := h.mul_inv_cancel hne
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)) hv
  rw [map_mul, map_sub, eval₂_T, map_one, one_zpow, Units.val_one, sub_self, zero_mul] at this
  exact zero_ne_one this

/-- `dim K[T, T⁻¹] = 1`: it is a localization of `K[T]` and not a field. -/
theorem ringKrullDim_laurent : ringKrullDim K[T;T⁻¹] = 1 := by
  apply le_antisymm
  · rw [← IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial K) (Polynomial.not_isField K)]
    refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap (Polynomial K) K[T;T⁻¹])) ?_
    refine Monotone.strictMono_of_injective (fun a b hab => Ideal.comap_mono hab) ?_
    exact PrimeSpectrum.localization_comap_injective K[T;T⁻¹]
      (Submonoid.powers (Polynomial.X : Polynomial K))
  · by_contra h'
    have h'' : ringKrullDim K[T;T⁻¹] ≤ 0 := Order.le_of_lt_succ (not_le.mp h')
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact not_isField_laurent K Ring.KrullDimLE.isField_of_isDomain

/-- The stabilizer of the point of `B𝔾_m` is `𝔾_m`, of dimension `1`: the fibre of
`(tgt, src) : 𝔾_m → Spec K ×_K Spec K` over the diagonal point is all of `Spec K[T, T⁻¹]`. -/
theorem stabDim_bGmField (x : (bGmField K).obj) : (bGmField K).stabDim x = 1 := by
  set g := pullback.lift (bGmField K).tgt (bGmField K).src (bGmField K).src_toBase.symm
  change topologicalKrullDim (g.fiber (pullback.diagonal (bGmField K).toBase x)) = 1
  rw [(g.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq]
  have hsub : Subsingleton ↥(pullback (𝟙 (Spec (CommRingCat.of K))) (𝟙 _)) :=
    (pullback.fst (𝟙 (Spec (CommRingCat.of K))) (𝟙 _)).homeomorph.injective.subsingleton
  have huniv : g ⁻¹' {pullback.diagonal (bGmField K).toBase x} = Set.univ :=
    Set.eq_univ_of_forall fun a => hsub.elim (g a) _
  rw [((Homeomorph.setCongr huniv).trans
    (Homeomorph.Set.univ _)).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum K[T;T⁻¹]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_laurent]

/-- `B𝔾_m` is not very good: its one point has `dim G = 1` and codimension `0`. -/
theorem not_isVeryGood_bGmField : ¬ (bGmField K).IsVeryGood := fun h => by
  obtain ⟨x⟩ : Nonempty (bGmField K).obj :=
    inferInstanceAs (Nonempty (Spec (CommRingCat.of K)))
  have : Subsingleton (bGmField K).obj :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of K)))
  have h0 : pointCodim {y | (bGmField K).stabDim y = (1 : ℕ)} ≤ 0 := by
    have hmax : IsMax (Specialization.toEquiv x) := fun y _ => by
      obtain ⟨z, rfl⟩ := Specialization.toEquiv.surjective y
      rw [Subsingleton.elim z x]
    exact le_trans (biInf_le _ (show x ∈ {y | (bGmField K).stabDim y = (1 : ℕ)} from
      (stabDim_bGmField K x).trans Nat.cast_one.symm)) (Order.coheight_eq_zero.mpr hmax).le
  exact not_lt_zero ((h 1 one_pos).trans_le h0)

end BGm

section

variable (R : Type u) [CommRing R]

/-- `μ₂ ⊆ Aut₂ O`: `(-1, id)` is an automorphism of `(O, ω^{1/2})`. -/
theorem inl_neg_one_mem_halfFormAut : SemidirectProduct.inl (-1) ∈ halfFormAut R := by
  change ((-1 : R⟦X⟧ˣ) : R⟦X⟧) ^ 2 = derivative R ((1 : R⟦X⟧ ≃ₐ[R] R⟦X⟧) X)
  simp

/-- The unit `2 ∈ ℚ[[t]]ˣ`. -/
noncomputable def twoUnit : ℚ⟦X⟧ˣ :=
  ⟨C 2, C (1 / 2), by rw [← map_mul]; norm_num, by rw [← map_mul]; norm_num⟩

/-- `(2, id)` is not in `Aut₂⁰ O(ℚ)` (`2² ≠ 1 = d t/dt`). -/
theorem inl_twoUnit_not_mem_halfFormAutZero :
    SemidirectProduct.inl twoUnit ∉ halfFormAutZero ℚ := by
  intro h
  have h' : (twoUnit : ℚ⟦X⟧) ^ 2 = derivative ℚ ((1 : ℚ⟦X⟧ ≃ₐ[ℚ] ℚ⟦X⟧) X) :=
    (Subgroup.mem_inf.mp h).1
  rw [AlgEquiv.one_apply, derivative_X] at h'
  have := congrArg constantCoeff h'
  norm_num [twoUnit] at this

/-- `t + a` can be substituted when `a` is nilpotent. -/
theorem hasSubst_X_add_C (a : R) (ha : IsNilpotent a) : HasSubst (X + C a : R⟦X⟧) := by
  show IsNilpotent (constantCoeff (X + C a : R⟦X⟧)); simpa using ha

/-- `(t + b)(t + a) = t` when `a + b = 0`. -/
theorem subst_X_add_C_X_add_C (a b : R) (ha : IsNilpotent a) (hab : a + b = 0) :
    subst (X + C a : R⟦X⟧) (X + C b : R⟦X⟧) = X := by
  rw [subst_add (hasSubst_X_add_C R a ha), subst_X (hasSubst_X_add_C R a ha), subst_C]
  change X + C a + C b = (X : R⟦X⟧)
  rw [add_assoc, ← map_add, hab, map_zero, add_zero]

/-- The translation `t ↦ t + ε` (`ε` nilpotent), a point of the ind-scheme `Aut O`. -/
noncomputable def shiftAut (ε : R) (hε : IsNilpotent ε) : contAut R :=
  let e : R⟦X⟧ ≃ₐ[R] R⟦X⟧ := AlgEquiv.ofAlgHom (substAlgHom (hasSubst_X_add_C R ε hε))
    (substAlgHom (hasSubst_X_add_C R (-ε) hε.neg))
    (AlgHom.ext fun f => by
      simp only [AlgHom.comp_apply, coe_substAlgHom, AlgHom.id_apply]
      rw [subst_comp_subst_apply (hasSubst_X_add_C R _ hε.neg) (hasSubst_X_add_C R _ hε),
        subst_X_add_C_X_add_C R _ _ hε (add_neg_cancel ε), X_subst])
    (AlgHom.ext fun f => by
      simp only [AlgHom.comp_apply, coe_substAlgHom, AlgHom.id_apply]
      rw [subst_comp_subst_apply (hasSubst_X_add_C R _ hε) (hasSubst_X_add_C R _ hε.neg),
        subst_X_add_C_X_add_C R _ _ hε.neg (neg_add_cancel ε), X_subst])
  have key : ∀ a, IsNilpotent a → ∀ φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧,
      (∀ f, φ f = subst (X + C a : R⟦X⟧) f) → IsSubstAut R φ := fun a ha φ hφ => by
    have hX : φ X = X + C a := by rw [hφ, subst_X (hasSubst_X_add_C R a ha)]
    exact ⟨by rw [hX]; exact hasSubst_X_add_C R a ha, fun f => by rw [hφ, hX]⟩
  ⟨e, key ε hε e fun f => congrFun (coe_substAlgHom (hasSubst_X_add_C R ε hε)) f,
    key (-ε) hε.neg e⁻¹ fun f => congrFun (coe_substAlgHom (hasSubst_X_add_C R (-ε) hε.neg)) f⟩

/-- The translation sends `t` to `t + ε`. -/
theorem shiftAut_X (ε : R) (hε : IsNilpotent ε) : (shiftAut R ε hε).1 X = X + C ε :=
  (congrFun (coe_substAlgHom (hasSubst_X_add_C R ε hε)) X).trans (subst_X (hasSubst_X_add_C R ε hε))

/-- `(1, t ↦ t + ε)` lies in `Aut₂ O` (`d(t + ε)/dt = 1`). -/
theorem inr_shiftAut_mem_halfFormAut (ε : R) (hε : IsNilpotent ε) :
    SemidirectProduct.inr (shiftAut R ε hε) ∈ halfFormAut R := by
  change ((1 : R⟦X⟧ˣ) : R⟦X⟧) ^ 2 = derivative R ((shiftAut R ε hε).1 X)
  rw [shiftAut_X]; simp

/-- For `ε ≠ 0`, `(1, t ↦ t + ε)` is not in `Aut₂⁰ O` (it moves the origin). -/
theorem inr_shiftAut_not_mem_halfFormAutZero (ε : R) (hε : IsNilpotent ε) (h0 : ε ≠ 0) :
    SemidirectProduct.inr (shiftAut R ε hε) ∉ halfFormAutZero R := by
  intro h
  have h2 := (Subgroup.mem_inf.mp h).2
  rw [Subgroup.mem_comap, SemidirectProduct.rightHom_inr, contAutZero, Subgroup.mem_subgroupOf,
    MulAction.mem_stabilizer_iff] at h2
  have hmem : (shiftAut R ε hε).1 • (X : R⟦X⟧) ∈
      (shiftAut R ε hε).1 • {f : R⟦X⟧ | constantCoeff f = 0} := Set.smul_mem_smul_set (by simp)
  rw [h2] at hmem
  change constantCoeff ((shiftAut R ε hε).1 X) = 0 at hmem
  rw [shiftAut_X] at hmem
  exact h0 (by simpa using hmem)

/-- The scaling `t ↦ a t` (`a ∈ Rˣ`), a point of the group scheme `Aut⁰ O`. -/
noncomputable def scaleAut (a : Rˣ) : contAut R :=
  let e : R⟦X⟧ ≃ₐ[R] R⟦X⟧ := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (rescale (a : R))
    (rescale (↑a⁻¹ : R))
    (by rw [← rescale_mul, Units.inv_mul, rescale_one])
    (by rw [← rescale_mul, Units.mul_inv, rescale_one]))
    fun r => by
      change rescale (a : R) (C r) = C r
      ext n
      rw [coeff_rescale, coeff_C]
      split_ifs with h
      · rw [h, pow_zero, one_mul]
      · rw [mul_zero]
  have key : ∀ b : Rˣ, ∀ φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧, (∀ f, φ f = rescale (b : R) f) →
      IsSubstAut R φ := fun b φ hφ => by
    have hX : φ X = (b : R) • X := by rw [hφ, rescale_X, smul_eq_C_mul]
    refine ⟨?_, fun f => by rw [hφ, hX, rescale_eq_subst]⟩
    rw [hX]
    exact HasSubst.of_constantCoeff_zero'
      (by rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero])
  ⟨e, key a e fun _ => rfl, key a⁻¹ e⁻¹ fun _ => rfl⟩

/-- The scaling acts by `rescale`. -/
theorem scaleAut_apply (a : Rˣ) (f : R⟦X⟧) : (scaleAut R a).1 f = rescale (a : R) f := rfl

/-- The unit `4 ∈ ℚˣ`. -/
noncomputable def fourUnit : ℚˣ := Units.mk0 4 (by norm_num)

/-- `(2, t ↦ 4t) ∈ Aut₂⁰ O(ℚ)`: `2² = 4 = d(4t)/dt`, and `t ↦ 4t` fixes the origin. -/
theorem mk_twoUnit_scaleAut_mem_halfFormAutZero :
    (⟨twoUnit, scaleAut ℚ fourUnit⟩ : ℚ⟦X⟧ˣ ⋊[unitsAut ℚ] contAut ℚ) ∈ halfFormAutZero ℚ := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · change (twoUnit : ℚ⟦X⟧) ^ 2 = derivative ℚ ((scaleAut ℚ fourUnit).1 X)
    rw [scaleAut_apply, rescale_X, ← smul_eq_C_mul, Derivation.map_smul, derivative_X,
      smul_eq_C_mul, mul_one]
    change (C (2 : ℚ)) ^ 2 = C 4
    rw [← map_pow]
    norm_num
  · rw [Subgroup.mem_comap, SemidirectProduct.rightHom_eq_right, contAutZero,
      Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
    have hc : ∀ (a : ℚ) (f : ℚ⟦X⟧), constantCoeff (rescale a f) = constantCoeff f := fun a f => by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply]
    ext f
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg, rfl⟩
      change constantCoeff ((scaleAut ℚ fourUnit).1 g) = 0
      rw [scaleAut_apply, hc, hg]
    · intro hf
      refine ⟨rescale ((fourUnit⁻¹ : ℚˣ) : ℚ) f, by rw [hc, hf], ?_⟩
      change rescale ((fourUnit : ℚˣ) : ℚ) (rescale ((fourUnit⁻¹ : ℚˣ) : ℚ) f) = f
      rw [← RingHom.comp_apply, ← rescale_mul, Units.inv_mul, rescale_one, RingHom.id_apply]

open scoped LaurentSeries in
/-- On `R[[t]] ⊆ R((t))`, `toCoordAut R φ` is `φ`. -/
theorem toCoordAut_ofPowerSeries (φ : contAut R) (f : R⟦X⟧) :
    ((toCoordAut R φ : LaurentSeries.coordAut R) : R⸨X⸩ ≃ₐ[R] R⸨X⸩)
      (HahnSeries.ofPowerSeries ℤ R f) = HahnSeries.ofPowerSeries ℤ R ((φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) f) :=
  IsLocalization.lift_eq _ f

/-- The comparison `Aut O(R) → LaurentSeries.coordAut R` is injective. -/
theorem toCoordAut_injective : Function.Injective (toCoordAut R) := fun φ ψ h =>
  Subtype.ext <| AlgEquiv.ext fun f => HahnSeries.ofPowerSeries_injective <| by
    rw [← toCoordAut_ofPowerSeries, ← toCoordAut_ofPowerSeries, h]

end

end AlgebraicGeometry.PlacidSanity

