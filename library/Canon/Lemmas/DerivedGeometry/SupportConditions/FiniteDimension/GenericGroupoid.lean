/-
A reduced groupoid of finite type over a field is faithfully flat over pairs of points.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.GenericFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Nerve
import Canon.Lemmas.DerivedGeometry.SupportConditions.TransitiveGroupoid

/-!
# Groupoids over a field are faithfully flat over pairs of points

Let `G` be the ring of arrows of a groupoid on the spectrum of a field `L`, with `K` its field of
invariants. If `G` is reduced and of finite type over `L ⊗[K] L`, then the map from that ring is
injective and faithfully flat: it is so over an open set, and the translates of a non-empty open
set of pairs of points by arrows meet every fibre of the projection.

## Main results

* `DerivedGeometry.SupportConditions.IsArrowRing`: the part of the axioms that is used.
* `DerivedGeometry.SupportConditions.IsArrowRing.injective_edgeMap`.
* `DerivedGeometry.SupportConditions.IsArrowRing.faithfullyFlat_edgeMap`.
* `DerivedGeometry.SupportConditions.IsGroupoidNerve.isArrowRing`: nerves satisfy the axioms.
-/

open CategoryTheory Limits TensorProduct

universe u

namespace DerivedGeometry.SupportConditions

variable {L G X : Type u} [Field L] [CommRing G] [CommRing X] [Algebra L G] (t : L →+* G)

/-- The target as a map of algebras over the invariants. -/
def targetAlgHom : L →ₐ[invariantField t] G where
  toRingHom := t
  commutes' r := r.2.symm

/-- The map from functions on pairs of points to functions on arrows. -/
noncomputable def edgeMap : L ⊗[invariantField t] L →ₐ[L] G :=
  Algebra.TensorProduct.lift (Algebra.ofId L G) (targetAlgHom t) fun _ _ => Commute.all _ _

/-- The value of the edge map on a pure tensor. -/
@[simp]
theorem edgeMap_tmul (a b : L) : edgeMap t (a ⊗ₜ b) = algebraMap L G a * t b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The ring of arrows `G` of a groupoid on a field, with the ring `X` of composable pairs: `X` is
glued from two arrows along their middle object and also along their common source. -/
structure IsArrowRing (e : G →+* L) (γ₀₁ γ₁₂ γ₀₂ : G →+* X) : Prop where
  /-- The identity arrow has the given source. -/
  unit_source : ∀ a, e (algebraMap L G a) = a
  /-- The identity arrow has the given target. -/
  unit_target : ∀ a, e (t a) = a
  /-- The composite keeps the target of the second arrow. -/
  target : ∀ a, γ₁₂ (t a) = γ₀₂ (t a)
  /-- Composable pairs are glued along the middle object. -/
  glue_middle : IsPushout (CommRingCat.ofHom t) (CommRingCat.ofHom (algebraMap L G))
    (CommRingCat.ofHom γ₀₁) (CommRingCat.ofHom γ₁₂)
  /-- Composable pairs are glued along the source. -/
  glue_source : IsPushout (CommRingCat.ofHom (algebraMap L G)) (CommRingCat.ofHom (algebraMap L G))
    (CommRingCat.ofHom γ₀₁) (CommRingCat.ofHom γ₀₂)

/-- In a pushout of algebras a linear functional on one factor contracts onto the other. -/
theorem exists_contraction {A C : Type u} [CommRing A] [CommRing C] [Algebra L A] [Algebra L C]
    {inl : A →+* X} {inr : C →+* X}
    (h : IsPushout (CommRingCat.ofHom (algebraMap L A)) (CommRingCat.ofHom (algebraMap L C))
      (CommRingCat.ofHom inl) (CommRingCat.ofHom inr)) (f : C →ₗ[L] L) :
    ∃ c : X →+ A, ∀ a x, c (inl a * inr x) = a * algebraMap L A (f x) := by
  let e := ((CommRingCat.isPushout_tensorProduct L A C).isoIsPushout _ _ h).commRingCatIsoToRingEquiv
  refine ⟨((TensorProduct.rid L A).toLinearMap ∘ₗ f.lTensor A).toAddMonoidHom.comp
    e.symm.toAddEquiv.toAddMonoidHom, fun a x => ?_⟩
  have hl : e (a ⊗ₜ 1) = inl a :=
    congr($((CommRingCat.isPushout_tensorProduct L A C).inl_isoIsPushout_hom _ _ h) a)
  have hr : e (1 ⊗ₜ x) = inr x :=
    congr($((CommRingCat.isPushout_tensorProduct L A C).inr_isoIsPushout_hom _ _ h) x)
  have he : e.symm (inl a * inr x) = a ⊗ₜ x := e.injective (by
    rw [e.apply_symm_apply, ← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul])
  change TensorProduct.rid L A (f.lTensor A (e.symm (inl a * inr x))) = _
  rw [he, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]

namespace IsArrowRing

variable {t} {e : G →+* L} {γ₀₁ γ₁₂ γ₀₂ : G →+* X} (h : IsArrowRing t e γ₀₁ γ₁₂ γ₀₂)

include h

/-- The composite keeps the source of the first arrow. -/
theorem source (a : L) : γ₀₁ (algebraMap L G a) = γ₀₂ (algebraMap L G a) :=
  congr($(h.glue_source.w) a)

/-- The first arrow ends where the second begins. -/
theorem middle (a : L) : γ₀₁ (t a) = γ₁₂ (algebraMap L G a) :=
  congr($(h.glue_middle.w) a)

/-- Pairs of points embed into arrows. -/
theorem injective_edgeMap : Function.Injective (edgeMap t) := by
  refine injective_of_groupoid t e h.unit_source h.unit_target (fun n a b hab f => ?_)
    (edgeMap t).toLinearMap.toAddMonoidHom (edgeMap_tmul t)
  obtain ⟨c, hc⟩ := @exists_contraction L X _ _ G G _ _ t.toAlgebra _ γ₀₁ γ₁₂ h.glue_middle f
  have h0 := congrArg γ₀₂ hab
  simp only [map_sum, map_mul, map_zero, ← h.source, ← h.target] at h0
  have h1 := congrArg c h0
  simpa only [map_sum, hc, map_zero, RingHom.algebraMap_toAlgebra] using h1

/-- Arrows of a reduced groupoid of finite type are faithfully flat over pairs of points. -/
theorem faithfullyFlat_edgeMap [IsReduced G] [IsNoetherianRing (L ⊗[invariantField t] L)]
    (hft : (edgeMap t).toRingHom.FiniteType) : (edgeMap t).toRingHom.FaithfullyFlat := by
  let K := invariantField t
  have : IsReduced (L ⊗[K] L) := isReduced_of_injective (edgeMap t) h.injective_edgeMap
  obtain ⟨f, hf0, hf⟩ :=
    RingHom.exists_faithfullyFlat_awayMap (edgeMap t).toRingHom h.injective_edgeMap hft
  -- the translations act on an arrow together with a point
  let α₀ : L ⊗[K] L →ₐ[K] G ⊗[K] L := Algebra.TensorProduct.map (targetAlgHom t) (AlgHom.id K L)
  let β₀ : L ⊗[K] L →ₐ[K] G ⊗[K] L :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom K L G) (AlgHom.id K L)
  let _ : Algebra K X := (γ₀₁.comp (algebraMap K G)).toAlgebra
  let m₁ : G →ₐ[K] X := { toRingHom := γ₀₁, commutes' := fun _ => rfl }
  let m₂ : L →ₐ[K] X :=
    { toRingHom := γ₀₂.comp t
      commutes' := fun r => by
        change γ₀₂ (t r) = γ₀₁ (algebraMap L G r)
        rw [h.source, ← show algebraMap L G r = t r from r.2] }
  let m₀ : G ⊗[K] L →ₐ[K] X :=
    Algebra.TensorProduct.lift m₁ m₂ fun _ _ => Commute.all _ _
  let φ := CommRingCat.ofHom (edgeMap t).toRingHom
  let α := CommRingCat.ofHom α₀.toRingHom
  let β := CommRingCat.ofHom β₀.toRingHom
  let inlB : CommRingCat.of L ⟶ CommRingCat.of (L ⊗[K] L) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let inlA : CommRingCat.of G ⟶ CommRingCat.of (G ⊗[K] L) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let m : CommRingCat.of (G ⊗[K] L) ⟶ CommRingCat.of X := CommRingCat.ofHom m₀.toRingHom
  have hinlφ : inlB ≫ φ = CommRingCat.ofHom (algebraMap L G) := by
    ext a
    change edgeMap t (a ⊗ₜ 1) = algebraMap L G a
    simp
  have hinlm : inlA ≫ m = CommRingCat.ofHom γ₀₁ := by
    ext g
    change m₁ g * m₂ 1 = γ₀₁ g
    simp [m₁]
  -- changing the base of the first point
  have base (u : L →ₐ[K] G) : IsPushout (CommRingCat.ofHom u.toRingHom) inlB inlA
      (CommRingCat.ofHom (Algebra.TensorProduct.map u (AlgHom.id K L)).toRingHom) := by
    refine IsPushout.of_left ?_ ?_ (CommRingCat.isPushout_tensorProduct K L L)
    · convert CommRingCat.isPushout_tensorProduct K G L using 1
      · ext r
        exact u.commutes r
      · ext b
        change Algebra.TensorProduct.map u (AlgHom.id K L) (1 ⊗ₜ b) = (1 : G) ⊗ₜ b
        simp
    · ext a
      change u a ⊗ₜ (1 : L) = Algebra.TensorProduct.map u (AlgHom.id K L) (a ⊗ₜ 1)
      simp
  have sqβ : IsPushout φ β (CommRingCat.ofHom γ₀₂) m := by
    refine (IsPushout.of_top ?_ ?_ (base (IsScalarTower.toAlgHom K L G))).flip
    · rw [hinlφ, hinlm]
      exact h.glue_source
    · refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
      change m₀ (β₀ z) = γ₀₂ (edgeMap t z)
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        simp only [β₀, m₀, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply]
        change _ = γ₀₂ (edgeMap t (a ⊗ₜ[invariantField t] b))
        rw [edgeMap_tmul, map_mul]
        change γ₀₁ (algebraMap L G a) * γ₀₂ (t b) = _
        rw [h.source]
  have sqα : IsPushout φ α (CommRingCat.ofHom γ₁₂) m := by
    refine (IsPushout.of_top ?_ ?_ (base (targetAlgHom t))).flip
    · rw [hinlφ, hinlm]
      exact h.glue_middle
    · refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
      change m₀ (α₀ z) = γ₁₂ (edgeMap t z)
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        simp only [α₀, m₀, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply]
        change _ = γ₁₂ (edgeMap t (a ⊗ₜ[invariantField t] b))
        rw [edgeMap_tmul, map_mul]
        change γ₀₁ (t a) * γ₀₂ (t b) = _
        rw [h.middle, h.target]
  refine CommRingCat.faithfullyFlat_of_isPushout_of_awayMap sqα sqβ ?_ hf fun p => ?_
  · exact MorphismProperty.of_isPushout (P := CommRingCat.flat)
      (base (IsScalarTower.toAlgHom K L G)).flip (RingHom.Flat.of_isField (Field.toIsField L) _)
  -- the translate of the open set meets the fibre over `p`
  obtain ⟨κ, hκ, π, hπ⟩ : ∃ (κ : Type u) (_ : Field κ) (π : L ⊗[K] L →+* κ),
      RingHom.ker π = p.asIdeal :=
    ⟨p.asIdeal.ResidueField, inferInstance, algebraMap _ _, Ideal.ker_algebraMap_residueField _⟩
  let _ : Algebra L κ := (π.comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra
  let π₂ : L →ₐ[K] κ :=
    { toRingHom := π.comp Algebra.TensorProduct.includeRight.toRingHom
      commutes' := fun r => by
        change π (1 ⊗ₜ algebraMap K L r) =
          π (algebraMap K L r ⊗ₜ 1)
        simp [Algebra.algebraMap_eq_smul_one, smul_tmul] }
  let ψ : G ⊗[K] L →ₐ[K] κ ⊗[L] G :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeRight : G →ₐ[L] κ ⊗[L] G).restrictScalars K)
      ((Algebra.TensorProduct.includeLeft : κ →ₐ[K] κ ⊗[L] G).comp π₂)
      fun _ _ => Commute.all _ _
  have hψβ : ∀ z, ψ (β₀ z) = π z ⊗ₜ 1 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
    | tmul a b =>
      simp only [β₀, ψ, π₂, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
        AlgHom.id_apply]
      change (1 : κ) ⊗ₜ[L] algebraMap L G a * (π (1 ⊗ₜ b)) ⊗ₜ (1 : G) = _
      rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.smul_def, mul_one, mul_one, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
        ← map_mul]
      simp
  have hψα : Function.Injective fun z => ψ (α₀ z) := by
    let ec := TensorProduct.AlgebraTensorModule.cancelBaseChange K L L κ L
    have key : ∀ z, ψ (α₀ z) = (edgeMap t).toLinearMap.lTensor κ
        (ec.symm (π₂.toLinearMap.rTensor L (TensorProduct.comm K L L z))) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        simp [α₀, ψ, ec]
        exact congrArg (fun g => π₂ b ⊗ₜ[L] g)
          (((edgeMap_tmul t 1 a).trans (by rw [map_one, one_mul]; rfl)).symm)
    simp only [key]
    exact (((Module.Flat.lTensor_preserves_injective_linearMap _ h.injective_edgeMap).comp
      ec.symm.injective).comp (Module.Flat.rTensor_preserves_injective_linearMap _
        π₂.toRingHom.injective)).comp (TensorProduct.comm K L L).injective
  have hnil : ¬ IsNilpotent (ψ (α₀ f)) := fun ⟨n, hn⟩ => hf0 (IsReduced.eq_zero _
    ⟨n, hψα (by simpa using hn)⟩)
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf] at hnil
  push Not at hnil
  obtain ⟨q, hq, hqf⟩ := hnil
  have : q.IsPrime := hq
  refine ⟨⟨q.comap ψ.toRingHom, Ideal.comap_isPrime _ _⟩, ?_, hqf⟩
  ext1
  have hcomp : ψ.toRingHom.comp β₀.toRingHom =
      (Algebra.TensorProduct.includeLeftRingHom : κ →+* κ ⊗[L] G).comp
        π := RingHom.ext hψβ
  change (q.comap ψ.toRingHom).comap β₀.toRingHom = p.asIdeal
  rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap,
    (Ideal.eq_bot_or_top (q.comap (Algebra.TensorProduct.includeLeftRingHom :
      κ →+* κ ⊗[L] G))).resolve_right (Ideal.comap_ne_top _ (Ideal.IsPrime.ne_top ‹_›)),
    ← RingHom.ker_eq_comap_bot, hπ]

end IsArrowRing

open FintypeCat in
/-- The arrows of a nerve whose objects form the spectrum of a field make an arrow ring. -/
theorem IsGroupoidNerve.isArrowRing {U : FintypeCat.{0} ⥤ CommRingCat.{u}}
    (hU : IsGroupoidNerve U) (ι : CommRingCat.of L ≅ U.obj point)
    [Algebra L (U.obj (of (Fin 2)))]
    (hs : CommRingCat.ofHom (algebraMap L (U.obj (of (Fin 2)))) = ι.hom ≫ U.map (vertex 0)) :
    ∃ (e : U.obj (of (Fin 2)) →+* L)
      (γ₀₁ γ₁₂ γ₀₂ : U.obj (of (Fin 2)) →+* U.obj ((appendRight point).obj (of (Fin 2)))),
      IsArrowRing (ι.hom ≫ U.map (vertex 1)).hom e γ₀₁ γ₁₂ γ₀₂ := by
  let b : of (Fin 2) ≅ (appendRight point).obj point :=
    FintypeCat.equivEquivIso
      { toFun := ![Sum.inl PUnit.unit, Sum.inr PUnit.unit]
        invFun := Sum.elim (fun _ => 0) (fun _ => 1)
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun x => by rcases x with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl }
  let e : of (Fin 2) ⟶ point := homMk fun _ => PUnit.unit
  let γ (i : Fin 2) := U.map (b.hom ≫ (appendRight point).map (vertex (S := of (Fin 2)) i))
  have glue (i : Fin 2) : IsPushout (ι.hom ≫ U.map (vertex (S := of (Fin 2)) i))
      (CommRingCat.ofHom (algebraMap L (U.obj (of (Fin 2)))))
      (U.map (inlHom (of (Fin 2)) point)) (γ i) := by
    refine (hU.isPushout (of (Fin 2)) point i).of_iso ι.symm (Iso.refl _) (U.mapIso b).symm
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp only [hs, Iso.symm_hom, Functor.mapIso_inv, Iso.inv_hom_id_assoc, ← U.map_comp]
      exact congrArg U.map (by rw [Iso.comp_inv_eq]; ext x; cases x; rfl)
    · simp
    · simp only [γ, Iso.symm_hom, Functor.mapIso_inv, Iso.refl_hom, Category.comp_id,
        ← U.map_comp, Iso.inv_hom_id_assoc]
  refine ⟨(U.map e ≫ ι.inv).hom, (U.map (inlHom (of (Fin 2)) point)).hom, (γ 1).hom, (γ 0).hom,
    ⟨fun a => ?_, fun a => ?_, fun a => ?_, glue 1, ?_⟩⟩
  · have h : CommRingCat.ofHom (algebraMap L (U.obj (of (Fin 2)))) ≫ U.map e ≫ ι.inv = 𝟙 _ := by
      rw [hs, Category.assoc, ← U.map_comp_assoc,
        show vertex (0 : of (Fin 2)) ≫ e = 𝟙 point from FintypeCat.hom_ext _ _ fun _ => rfl, U.map_id,
        Category.id_comp, Iso.hom_inv_id]
    exact congr($h a)
  · have h : (ι.hom ≫ U.map (vertex 1)) ≫ U.map e ≫ ι.inv = 𝟙 _ := by
      rw [Category.assoc, ← U.map_comp_assoc,
        show vertex (1 : of (Fin 2)) ≫ e = 𝟙 point from FintypeCat.hom_ext _ _ fun _ => rfl, U.map_id,
        Category.id_comp, Iso.hom_inv_id]
    exact congr($h a)
  · have h : (ι.hom ≫ U.map (vertex 1)) ≫ γ 1 = (ι.hom ≫ U.map (vertex 1)) ≫ γ 0 := by
      simp only [γ, Category.assoc, ← U.map_comp]
      exact congrArg (fun f => ι.hom ≫ U.map f) (by ext x; cases x; rfl)
    exact congr($h a)
  · have h := glue 0
    rw [← hs] at h
    exact h

end DerivedGeometry.SupportConditions
