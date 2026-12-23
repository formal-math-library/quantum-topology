import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Hom
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.LocalFrame
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Change of base of cokernels, frames and divisors

A change of base of a map of twists maps the cokernels on a chart and the functions on the divisor,
the latter being again a change of base. A frame up to a scalar becomes, over an algebra in which
the scalar is invertible, a frame; so does a basis up to a scalar.

## Main statements

* `DetCohomology.Weil.ChartHom.isBaseChange_mapQuot`, `DetCohomology.Weil.ChartHom.frame`,
  `DetCohomology.Weil.ChartHom.mapX_frame`.
* `DetCohomology.Weil.NearBasis.baseChange`.
-/

open Module

universe u

namespace DetCohomology.Weil

open CokernelFrame (cokernel)

section IsBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {T T' W W' : Type u}
  [AddCommGroup T] [AddCommGroup T'] [AddCommGroup W] [AddCommGroup W'] [Module R T] [Module R T']
  [Module R W] [Module R W'] [Module S T'] [Module S W'] [IsScalarTower R S T']
  [IsScalarTower R S W']

/-- A quotient of a change of base by a spanning kernel is a change of base. -/
theorem isBaseChange_of_surjective {f : W →ₗ[R] W'} (hf : IsBaseChange S f) {π : W →ₗ[R] T}
    {π' : W' →ₗ[S] T'} (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    {q : T →ₗ[R] T'} (hq : ∀ x, q (π x) = π' (f x))
    (hker : ∀ y, π' y = 0 → y ∈ Submodule.span S (f '' {x | π x = 0})) : IsBaseChange S q := by
  let b : TensorProduct R S T →ₗ[S] T' :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton S _ q)
  let l : W' →ₗ[S] TensorProduct R S T := hf.lift ((TensorProduct.mk R S T 1).comp π)
  have hb : ∀ x, b (1 ⊗ₜ x) = q x := fun x ↦ by simp [b]
  have hbl : b.comp l = π' := hf.algHom_ext _ _ fun x ↦ by
    rw [LinearMap.comp_apply, hf.lift_eq, ← hq]; exact hb _
  have hl : ∀ y, π' y = 0 → l y = 0 := fun y hy ↦ by
    refine Submodule.span_induction ?_ (map_zero l) (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun c a _ ha ↦ by simp [ha]) (hker y hy)
    rintro _ ⟨x, hx, rfl⟩
    rw [hf.lift_eq, LinearMap.comp_apply, show π x = 0 from hx, map_zero]
  have hls : Function.Surjective l := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero l⟩
    | tmul c x =>
      obtain ⟨w, rfl⟩ := hπ x
      refine ⟨c • f w, ?_⟩
      rw [map_smul, hf.lift_eq, LinearMap.comp_apply, TensorProduct.mk_apply,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add l a b⟩
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective b ⟨?_, ?_⟩) hb
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ := hls z
    exact hl y (by rw [← hbl]; exact hz)
  · intro t
    obtain ⟨y, rfl⟩ := hπ' t
    exact ⟨l y, LinearMap.congr_fun hbl y⟩

/-- A spanning map into a change of base through a split injection is a change of base. -/
theorem isBaseChange_of_split {q : T →ₗ[R] T'} {qW : W →ₗ[R] W'} (hW : IsBaseChange S qW)
    (hspan : ∀ y, y ∈ Submodule.span S (Set.range q)) {s : T →ₗ[R] W} {p : W →ₗ[R] T}
    (hps : p.comp s = LinearMap.id) (s' : T' →ₗ[S] W') (hs : ∀ x, s' (q x) = qW (s x)) :
    IsBaseChange S q := by
  let b : TensorProduct R S T →ₗ[S] T' :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton S _ q)
  have hb : ∀ x, b (1 ⊗ₜ x) = q x := fun x ↦ by simp [b]
  have hcomp : s'.comp b = hW.equiv.toLinearMap.comp (s.baseChange S) :=
    (TensorProduct.isBaseChange R T S).algHom_ext _ _ fun x ↦ by
      simp [b, hs, IsBaseChange.equiv_tmul]
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective b ⟨?_, ?_⟩) hb
  · have hinj : Function.Injective (s.baseChange S) := Function.LeftInverse.injective
      (g := p.baseChange S) fun z ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hps, LinearMap.baseChange_id,
          LinearMap.id_apply]
    refine Function.Injective.of_comp (f := s') ?_
    rw [← LinearMap.coe_comp, hcomp, LinearMap.coe_comp]
    exact hW.equiv.injective.comp hinj
  · intro y
    refine (Submodule.span_le (p := LinearMap.range b)).2 ?_ (hspan y)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hb x⟩

end IsBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {P P' : Type u} [CommRing P] [Algebra R P] [CommRing P'] [Algebra S P'] [Algebra R P']
  [IsScalarTower R S P'] {r : ℕ}

section Generic

variable {φ : P →ₐ[R] P'} {A : Subalgebra R P} {A' : Subalgebra S P'} {M N : Obj P}
  {M' N' : Obj P'} {jM : M.carrier →ₗ[R] M'.carrier} {jN : N.carrier →ₗ[R] N'.carrier}
  {f : M.carrier →ₗ[P] N.carrier} {f' : M'.carrier →ₗ[P'] N'.carrier}
  {U : Submodule A M.carrier} {V : Submodule A N.carrier}
  {U' : Submodule A' M'.carrier} {V' : Submodule A' N'.carrier}

/-- The map of cokernels on a chart. -/
def mapCokernel (hc : ∀ x, jN (f x) = f' (jM x)) (hU : Spans S jM (U : Set M.carrier) U')
    (hV : Spans S jN (V : Set N.carrier) V') :
    cokernel f U V →ₗ[R] cokernel f' U' V' where
  toFun := Quotient.map' (fun x : V ↦ (⟨jN x, hV.mapsTo _ x.2⟩ : V')) fun x y hxy ↦ by
    rw [Submodule.quotientRel_def] at hxy ⊢
    obtain ⟨w, hw, e⟩ := hxy
    refine ⟨jM w, hU.mapsTo _ hw, ?_⟩
    show f' (jM w) = jN (x : N.carrier) - jN y
    rw [← hc, ← map_sub]
    exact congrArg jN e
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add jN x.1 y.1))
  map_smul' := by
    rintro c ⟨x⟩
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact map_smul jN c x.1

@[simp]
theorem mapCokernel_mk (hc : ∀ x, jN (f x) = f' (jM x)) (hU : Spans S jM (U : Set M.carrier) U')
    (hV : Spans S jN (V : Set N.carrier) V') (x : V) :
    mapCokernel hc hU hV (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨jN x, hV.mapsTo _ x.2⟩ : V') :=
  rfl

/-- The cokernels change base when the sections of the target do. -/
theorem isBaseChange_mapCokernel (hc : ∀ x, jN (f x) = f' (jM x))
    (hU : Spans S jM (U : Set M.carrier) U') (hV : Spans S jN (V : Set N.carrier) V')
    (hbc : IsBaseChange S (Spans.restrict (U := V.restrictScalars R)
      (U' := V'.restrictScalars S) (j := jN) hV))
    (hf : ∀ x ∈ U, f x ∈ V) : IsBaseChange S (mapCokernel hc hU hV) := by
  let π : V.restrictScalars R →ₗ[R] cokernel f U V :=
    { toFun := fun x ↦ Submodule.Quotient.mk (⟨x.1, x.2⟩ : V)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π' : V'.restrictScalars S →ₗ[S] cokernel f' U' V' :=
    { toFun := fun x ↦ Submodule.Quotient.mk (⟨x.1, x.2⟩ : V')
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine isBaseChange_of_surjective (π := π) (π' := π') hbc ?_ ?_ (fun x ↦ rfl) fun y hy ↦ ?_
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨⟨y.1, y.2⟩, rfl⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨⟨y.1, y.2⟩, rfl⟩
  obtain ⟨w, hw, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
  suffices h : (V'.restrictScalars S).subtype y ∈ (Submodule.span S
      (Spans.restrict (U := V.restrictScalars R) (U' := V'.restrictScalars S) (j := jN) hV ''
        {x | π x = 0})).map (V'.restrictScalars S).subtype by
    obtain ⟨z, hz, ez⟩ := h
    rwa [Subtype.ext ez] at hz
  · rw [Submodule.map_span, ← Set.image_comp, show (V'.restrictScalars S).subtype y = f' w from
      e.symm]
    have hw' := hU.mem_span w hw
    clear e hw
    induction hw' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact Submodule.subset_span ⟨⟨f u, hf u hu⟩,
        (Submodule.Quotient.mk_eq_zero _).2 ⟨u, hu, rfl⟩, hc u⟩
    | zero => simp
    | add a c _ _ ha hc' => rw [map_add]; exact add_mem ha hc'
    | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c ha

end Generic

/-- A change of base of a map of twists on one chart. -/
structure ChartHom {φ : P →ₐ[R] P'} {E : Setting P r} {E' : Setting P' r} {T₁ T₂ : Triple E}
    {T₁' T₂' : Triple E'} {A : Subalgebra R P} (σ : TripleHom T₁ T₂) (σ' : TripleHom T₁' T₂')
    (SE : Submodule A E.E.carrier) (SY : Submodule A T₁.Y.carrier)
    (SY₂ : Submodule A T₂.Y.carrier) {A' : Subalgebra S P'} (SE' : Submodule A' E'.E.carrier)
    (SY' : Submodule A' T₁'.Y.carrier) (SY₂' : Submodule A' T₂'.Y.carrier)
    (mE : BaseMap S φ E.E E'.E) (mY : BaseMap S φ T₁.Y T₁'.Y) (mY₂ : BaseMap S φ T₂.Y T₂'.Y) :
    Prop where
  comm : ∀ x, mY₂.toLin (σ.Y x) = σ'.Y (mY.toLin x)
  mapsTo_Y : ∀ y ∈ SY, σ.Y y ∈ SY₂
  ring : Spans S φ (A : Set P) (A' : Set P')
  spanE : Spans S mE.toLin (SE : Set E.E.carrier) (SE' : Set E'.E.carrier)
  spanY : Spans S mY.toLin (SY : Set T₁.Y.carrier) (SY' : Set T₁'.Y.carrier)
  spanY₂ : Spans S mY₂.toLin (SY₂ : Set T₂.Y.carrier) (SY₂' : Set T₂'.Y.carrier)

namespace ChartHom

variable {φ : P →ₐ[R] P'} {E : Setting P r} {E' : Setting P' r} {T₁ T₂ : Triple E}
  {T₁' T₂' : Triple E'} {A : Subalgebra R P} {σ : TripleHom T₁ T₂} {σ' : TripleHom T₁' T₂'}
  {SE : Submodule A E.E.carrier} {SY : Submodule A T₁.Y.carrier}
  {SY₂ : Submodule A T₂.Y.carrier} {A' : Subalgebra S P'} {SE' : Submodule A' E'.E.carrier}
  {SY' : Submodule A' T₁'.Y.carrier} {SY₂' : Submodule A' T₂'.Y.carrier}
  {mE : BaseMap S φ E.E E'.E} {mY : BaseMap S φ T₁.Y T₁'.Y} {mY₂ : BaseMap S φ T₂.Y T₂'.Y}
  (H : ChartHom σ σ' SE SY SY₂ SE' SY' SY₂' mE mY mY₂)

include H in
theorem map_mem_ideal {p : A} (hp : p ∈ σ.ideal SY SY₂) :
    (⟨φ p, H.ring.mapsTo _ p.2⟩ : A') ∈ σ'.ideal SY' SY₂' := by
  intro y hy
  have hy' := H.spanY₂.mem_span y hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨w, hw, e⟩ := hp x hx
    exact ⟨mY.toLin w, H.spanY.mapsTo _ hw, by rw [← H.comm, e, mY₂.map_smul]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨w, hw, e⟩ := ha
    obtain ⟨w', hw', e'⟩ := hb
    exact ⟨w + w', add_mem hw hw', by rw [map_add, e, e', smul_add]⟩
  | smul c a _ ha =>
    obtain ⟨w, hw, e⟩ := ha
    exact ⟨c • w, (SY'.restrictScalars S).smul_mem c hw,
      by rw [LinearMap.map_smul_of_tower, e, smul_comm]⟩

/-- The map of the functions on the divisor. -/
def mapQuot : (A ⧸ σ.ideal SY SY₂) →ₗ[R] A' ⧸ σ'.ideal SY' SY₂' where
  toFun := Quotient.map' (fun p : A ↦ (⟨φ p, H.ring.mapsTo _ p.2⟩ : A')) fun x y hxy ↦ by
    rw [Submodule.quotientRel_def] at hxy ⊢
    convert H.map_mem_ideal hxy using 1
    exact Subtype.ext (map_sub φ _ _).symm
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add φ x.1 y.1))
  map_smul' := by
    rintro c ⟨x⟩
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact map_smul φ c x.1

theorem mapQuot_mk (p : A) :
    H.mapQuot (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ ⟨φ p, H.ring.mapsTo _ p.2⟩ :=
  rfl

include H in
theorem span_range_mapQuot (y : A' ⧸ σ'.ideal SY' SY₂') :
    y ∈ Submodule.span S (Set.range H.mapQuot) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  let π : A'.toSubmodule →ₗ[S] A' ⧸ σ'.ideal SY' SY₂' :=
    { toFun := fun x ↦ Ideal.Quotient.mk _ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span S (φ '' (A : Set P)) ≤
      ((Submodule.span S (Set.range H.mapQuot)).comap π).map A'.toSubmodule.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨φ q, H.ring.mapsTo q hq⟩,
      Submodule.subset_span ⟨Ideal.Quotient.mk _ ⟨q, hq⟩, H.mapQuot_mk _⟩, rfl⟩
  obtain ⟨z, hz, e⟩ := hle (H.ring.mem_span a.1 a.2)
  obtain rfl : z = ⟨a.1, a.2⟩ := Subtype.ext e
  exact hz

/-- The functions on the new divisor into copies of the new cokernel, by the images of the elements
spanning the twist of the target. -/
def quotientToCokernels (K₂ : TripleCover T₂ SE SY₂) :
    (A' ⧸ σ'.ideal SY' SY₂') →ₗ[S] Fin K₂.coverE.size → cokernel σ'.Y SY' SY₂' :=
  (LinearMap.pi fun m ↦ Submodule.liftQ (σ'.ideal SY' SY₂') (LinearMap.toSpanSingleton A' _
    (Submodule.Quotient.mk
      (⟨mY₂.toLin (K₂.l m), H.spanY₂.mapsTo _ (K₂.l_mem m)⟩ : SY₂'))) fun a ha ↦ by
    obtain ⟨w, hw, e⟩ := ha _ (H.spanY₂.mapsTo _ (K₂.l_mem m))
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨w, hw, e⟩).restrictScalars S

theorem quotientToCokernels_mapQuot (K₂ : TripleCover T₂ SE SY₂)
    (x : A ⧸ σ.ideal SY SY₂) (m : Fin K₂.coverE.size) :
    H.quotientToCokernels K₂ (H.mapQuot x) m =
      mapCokernel H.comm H.spanY H.spanY₂ (σ.quotientToCokernels K₂ x m) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [σ.quotientToCokernels_mk, mapCokernel_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (mY₂.map_smul _ _).symm)

include H in
/-- The functions on the divisor change base. -/
theorem isBaseChange_mapQuot {u : Pˣ} (C : Chart R u) (hC : C.ring = A)
    (K₂ : TripleCover T₂ SE SY₂) : IsBaseChange S H.mapQuot := by
  subst hC
  have hY₂ : IsBaseChange S (Spans.restrict (U := SY₂.restrictScalars R)
      (U' := SY₂'.restrictScalars S) (j := mY₂.toLin) H.spanY₂) :=
    K₂.coverY.isBaseChange_restrict C mY₂.isBaseChange H.spanY₂
  have hT := isBaseChange_mapCokernel (f := σ.Y) (f' := σ'.Y) H.comm H.spanY H.spanY₂ hY₂
    H.mapsTo_Y
  obtain ⟨p, hps⟩ := σ.exists_section_quotient (SY := SY) K₂
  refine isBaseChange_of_split (qW := LinearMap.pi fun m ↦
      (mapCokernel H.comm H.spanY H.spanY₂).comp (LinearMap.proj m))
    (IsBaseChange.pi _ fun _ ↦ hT) H.span_range_mapQuot hps (H.quotientToCokernels K₂)
    fun x ↦ funext fun m ↦ H.quotientToCokernels_mapQuot K₂ x m

end ChartHom

end DetCohomology.Weil
