import Canon.AlgebraicTopology.Spectrum.EInfinityRing.ObstructionTheory

section

universe u v w

open CategoryTheory OnePoint

local notation "𝕊" t:max => OnePoint (EuclideanSpace ℝ (Fin t))

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `S⁰` is discrete: a finite T₁ space. -/
private lemma discreteTopology_sphereZero : DiscreteTopology (𝕊 0) :=
  haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩
  haveI : Finite (𝕊 0) := inferInstanceAs (Finite (Option (EuclideanSpace ℝ (Fin 0))))
  Finite.instDiscreteTopology

attribute [local instance] discreteTopology_sphereZero

/-- The two points of `S⁰`: `∞` and `0`. -/
private lemma sphereZero_cases (s : 𝕊 0) : s = ∞ ∨ s = OnePoint.some 0 := by
  induction s using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe x => exact Or.inr (congrArg OnePoint.some (PiLp.ext fun i => i.elim0))

/-- The map `S⁰ → Y` with `∞ ↦ a`, `0 ↦ b`. -/
private def sphereZeroMap {Y : Type*} [TopologicalSpace Y] (a b : Y) : C(𝕊 0, Y) :=
  ⟨fun s => s.elim a fun _ => b, continuous_of_discreteTopology⟩

/-- Degenerate case `t = 0`: `(ev_∞, ev_0) : (X^{S⁰})_V → X_V × X_V` is a bijection, so
`X^{S⁰} = X × X` (the unpointed cotensor `F(S⁰₊, X)`, not the based `F(S⁰, X) = X`).
Catalogue: ht-con-dual-numbers-algebra. -/
theorem Prespectrum.evalCotensor_sphereZero_bijective {A : IndexingSet U}
    (X : Prespectrum.{u, w} A) (V : A) :
    Function.Bijective fun g : (X.cotensor (𝕊 0)).space V =>
      ((X.evalCotensor (∞ : 𝕊 0)).map V g,
        (X.evalCotensor (OnePoint.some (0 : EuclideanSpace ℝ (Fin 0)))).map V g) := by
  constructor
  · intro g g' h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply ContinuousMap.ext
    intro s
    rcases sphereZero_cases s with rfl | rfl
    · exact h₁
    · exact h₂
  · rintro ⟨a, b⟩
    exact ⟨sphereZeroMap a b, rfl⟩

/-- The constant maps are a section of every evaluation: `ev_k ∘ c = id` on `X`.
Catalogue: ht-con-dual-numbers-algebra. -/
theorem Prespectrum.constCotensor_comp_evalCotensor {A : IndexingSet U}
    (X : Prespectrum.{u, w} A) {K : Type} [TopologicalSpace K] (k : K) :
    X.constCotensor K ≫ X.evalCotensor k = 𝟙 X :=
  Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)

/-- Maps into `X^{S⁰}` are determined by their composites with `ev_∞` and `ev_0`. -/
private lemma cotensor_sphereZero_hom_ext {A : IndexingSet U} {Z X : Prespectrum.{u, w} A}
    {a b : Z ⟶ X.cotensor (𝕊 0)} (h₁ : a ≫ X.evalCotensor ∞ = b ≫ X.evalCotensor ∞)
    (h₂ : a ≫ X.evalCotensor (OnePoint.some 0) = b ≫ X.evalCotensor (OnePoint.some 0)) :
    a = b :=
  Prespectrum.Hom.ext <| funext fun V => ContinuousMap.ext fun z =>
    (X.evalCotensor_sphereZero_bijective V).1 <|
      Prod.ext (congrArg (fun k : Z ⟶ X => k.map V z) h₁)
        (congrArg (fun k : Z ⟶ X => k.map V z) h₂)

/-- The map `Z → X^{S⁰}` with `ev_∞`-component `a` and `ev_0`-component `b`. -/
private def cotensorSphereZeroLift {A : IndexingSet U} {Z X : Prespectrum.{u, w} A}
    (a b : Z ⟶ X) : Z ⟶ X.cotensor (𝕊 0) where
  map V := ⟨fun z => sphereZeroMap (a.map V z) (b.map V z), by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_prod_of_discrete_right.2 fun s => ?_
    rcases sphereZero_cases s with rfl | rfl
    · exact (a.map V).continuous
    · exact (b.map V).continuous⟩
  map_base V := ContinuousMap.ext fun s => by
    rcases sphereZero_cases s with rfl | rfl
    · exact a.map_base V
    · exact b.map_base V
  map_structureMap V W h p := ContinuousMap.ext fun s => by
    rcases sphereZero_cases s with rfl | rfl
    · exact a.map_structureMap V W h p
    · exact b.map_structureMap V W h p

end CoordinateFree

namespace ComplementaryLemmas.OperadMonad.SphereCotensor

open CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {C : OperadOverL.{u, w} U} {T : OperadMonad.{u, v, w} C} {E : T.toMonad.Algebra}

/-- `E^{S^t}` is a `C`-algebra over and under `E`: the constant maps `E → E^{S^t}` form a map of
`C`-algebras splitting the augmentation.
Catalogue: ht-con-dual-numbers-algebra. -/
theorem exists_const_comp_aug {t : ℕ} (P : T.SphereCotensor E t) :
    ∃ η : E ⟶ P.alg, η.f.hom = E.A.obj.constCotensor (𝕊 t) ≫ P.iso.inv ∧ η ≫ P.aug = 𝟙 E := by
  have key : ∀ s, (ObjectProperty.homMk (E.A.obj.constCotensor (𝕊 t) ≫ P.iso.inv) :
      E.A ⟶ P.alg.A) ≫ (P.eval s).f = 𝟙 E.A := by
    intro s
    refine ObjectProperty.hom_ext (P := Prespectrum.IsSpectrum) ?_
    change E.A.obj.constCotensor (𝕊 t) ≫ P.iso.inv ≫ (P.eval s).f.hom = 𝟙 E.A.obj
    rw [P.eval_f, Iso.inv_hom_id_assoc]
    exact E.A.obj.constCotensor_comp_evalCotensor s
  obtain ⟨η, hη⟩ := P.lift E (ObjectProperty.homMk (E.A.obj.constCotensor (𝕊 t) ≫ P.iso.inv))
    fun s => ⟨𝟙 E, by rw [Monad.Algebra.id_f, key]⟩
  refine ⟨η, by simp only [hη, ObjectProperty.homMk_hom], ?_⟩
  refine Monad.Algebra.Hom.ext ?_
  rw [Monad.Algebra.comp_f, hη, Monad.Algebra.id_f]
  exact key _

/-- Degenerate case `t = 0`: the fibre of the augmentation `E^{S⁰} → E` over the basepoint is
`E` (the summand `Σ^{-t}E`), by evaluation at `0 ∈ S⁰`, at every level.
Catalogue: ht-con-dual-numbers-algebra. -/
theorem aug_fibre_sphereZero_bijective (P : T.SphereCotensor E 0)
    (V : (IndexingSet.univ : IndexingSet U)) :
    Function.Bijective fun x : {x : P.alg.A.obj.space V // P.aug.f.hom.map V x = E.A.obj.base V} =>
      (P.eval (OnePoint.some (0 : EuclideanSpace ℝ (Fin 0)))).f.hom.map V x.1 := by
  have hinv : ∀ g, P.iso.hom.map V (P.iso.inv.map V g) = g := fun g =>
    congrArg (fun f : E.A.obj.cotensor (𝕊 0) ⟶ E.A.obj.cotensor (𝕊 0) => f.map V g)
      P.iso.inv_hom_id
  have hhom : ∀ x, P.iso.inv.map V (P.iso.hom.map V x) = x := fun x =>
    congrArg (fun f : P.alg.A.obj ⟶ P.alg.A.obj => f.map V x) P.iso.hom_inv_id
  have heval : ∀ s x, (P.eval s).f.hom.map V x =
      (E.A.obj.evalCotensor s).map V (P.iso.hom.map V x) := fun s x =>
    congrArg (fun f : P.alg.A.obj ⟶ E.A.obj => f.map V x) (P.eval_f s)
  have hS := E.A.obj.evalCotensor_sphereZero_bijective V
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    change (P.eval ∞).f.hom.map V x = _ at hx
    change (P.eval ∞).f.hom.map V y = _ at hy
    change (P.eval _).f.hom.map V x = (P.eval _).f.hom.map V y at hxy
    rw [heval] at hx hy
    rw [heval, heval] at hxy
    have h : P.iso.hom.map V x = P.iso.hom.map V y := hS.1 (Prod.ext (hx.trans hy.symm) hxy)
    refine Subtype.ext ?_
    change x = y
    rw [← hhom x, ← hhom y, h]
  · intro e
    obtain ⟨g, hg⟩ := hS.2 (E.A.obj.base V, e)
    refine ⟨⟨P.iso.inv.map V g, ?_⟩, ?_⟩
    · change (P.eval ∞).f.hom.map V _ = _
      rw [heval, hinv]
      exact congrArg Prod.fst hg
    · change (P.eval _).f.hom.map V _ = _
      rw [heval, hinv]
      exact congrArg Prod.snd hg

/-- A lift through the augmentation determines the map it lifts: lifts of distinct
`f, f' : Y → E` are distinct maps `Y → E^{S^t}` (the lifts of `f` are a fibre).
Catalogue: ht-con-dual-numbers-algebra. -/
theorem eq_of_lift_val_eq {t : ℕ} (P : T.SphereCotensor E t) {Y : T.toMonad.Algebra}
    {f f' : Y ⟶ E} (g : P.Lift f) (g' : P.Lift f') (h : g.1 = g'.1) : f = f' := by
  rw [← g.2, ← g'.2, h]

/-- The constant lift: every map of `C`-algebras `f : Y → E` lifts through the augmentation
`E^{S^t} → E`, by `Y → E → E^{S^t}` (the basepoint of `π_t(C-alg(Y, E), f)`).
Catalogue: ht-con-dual-numbers-algebra. -/
theorem lift_nonempty {t : ℕ} (P : T.SphereCotensor E t) {Y : T.toMonad.Algebra} (f : Y ⟶ E) :
    Nonempty (P.Lift f) := by
  let g : Y.A ⟶ P.alg.A :=
    ObjectProperty.homMk (f.f.hom ≫ E.A.obj.constCotensor (𝕊 t) ≫ P.iso.inv)
  have hg : ∀ s, g ≫ (P.eval s).f = f.f := fun s => by
    refine ObjectProperty.hom_ext (P := Prespectrum.IsSpectrum) ?_
    change f.f.hom ≫ E.A.obj.constCotensor (𝕊 t) ≫ P.iso.inv ≫ (P.eval s).f.hom = f.f.hom
    rw [P.eval_f, Iso.inv_hom_id_assoc, Prespectrum.constCotensor_comp_evalCotensor,
      Category.comp_id]
  obtain ⟨ψ, hψ⟩ := P.lift Y g fun s => ⟨f, (hg s).symm⟩
  refine ⟨⟨ψ, Monad.Algebra.Hom.ext ?_⟩⟩
  rw [Monad.Algebra.comp_f, hψ]
  exact hg ∞

/-- `(k ≫ ev_s)` on underlying prespectra is evaluation at `s` of `k` followed by the
identification `E^{S^t} ≅ map(S^t, E)`. -/
private lemma comp_eval_f_hom {t : ℕ} (P : T.SphereCotensor E t) {Y : T.toMonad.Algebra}
    (k : Y ⟶ P.alg) (s : 𝕊 t) :
    (k ≫ P.eval s).f.hom = k.f.hom ≫ P.iso.hom ≫ E.A.obj.evalCotensor s := by
  rw [← P.eval_f]
  rfl

/-- Degenerate case `t = 0`: lifts of `f : Y → E` through the augmentation `E^{S⁰} → E` are the
maps of `C`-algebras `Y → E`, by evaluation at `0 ∈ S⁰` (based maps `(S⁰, ∞) → (C-alg(Y, E), f)`
are points of `C-alg(Y, E)`).
Catalogue: ht-con-dual-numbers-algebra. -/
theorem lift_sphereZero_bijective (P : T.SphereCotensor E 0) {Y : T.toMonad.Algebra}
    (f : Y ⟶ E) :
    Function.Bijective fun g : P.Lift f => g.1 ≫ P.eval (OnePoint.some 0) := by
  constructor
  · rintro ⟨g, hg⟩ ⟨g', hg'⟩ h
    change g ≫ P.eval _ = g' ≫ P.eval _ at h
    refine Subtype.ext (Monad.Algebra.Hom.ext
      (ObjectProperty.hom_ext (P := Prespectrum.IsSpectrum) ?_))
    rw [← cancel_mono P.iso.hom]
    refine cotensor_sphereZero_hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ← comp_eval_f_hom, ← comp_eval_f_hom]
      change (g ≫ P.aug).f.hom = (g' ≫ P.aug).f.hom
      rw [hg, hg']
    · rw [Category.assoc, Category.assoc, ← comp_eval_f_hom, ← comp_eval_f_hom, h]
  · intro φ
    let g : Y.A ⟶ P.alg.A := ObjectProperty.homMk
      (cotensorSphereZeroLift f.f.hom φ.f.hom ≫ P.iso.inv)
    have hg : ∀ s, g ≫ (P.eval s).f =
        ObjectProperty.homMk (cotensorSphereZeroLift f.f.hom φ.f.hom ≫
          E.A.obj.evalCotensor s) := fun s => by
      refine ObjectProperty.hom_ext (P := Prespectrum.IsSpectrum) ?_
      change cotensorSphereZeroLift f.f.hom φ.f.hom ≫ P.iso.inv ≫ (P.eval s).f.hom = _
      rw [P.eval_f, Iso.inv_hom_id_assoc]
      rfl
    obtain ⟨ψ, hψ⟩ := P.lift Y g fun s => by
      rcases sphereZero_cases s with rfl | rfl
      · exact ⟨f, by rw [hg]; rfl⟩
      · exact ⟨φ, by rw [hg]; rfl⟩
    refine ⟨⟨ψ, Monad.Algebra.Hom.ext ?_⟩, Monad.Algebra.Hom.ext ?_⟩
    · rw [Monad.Algebra.comp_f, hψ]
      exact (hg ∞).trans rfl
    · change ψ.f ≫ (P.eval _).f = φ.f
      rw [hψ]
      exact (hg _).trans rfl

end ComplementaryLemmas.OperadMonad.SphereCotensor

end
