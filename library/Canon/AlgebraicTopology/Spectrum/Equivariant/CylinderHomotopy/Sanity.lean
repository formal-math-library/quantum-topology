import Canon.AlgebraicTopology.Spectrum.Equivariant.CylinderHomotopy
import Canon.Models.CylinderHomotopyModels

/-!
# Tests for homotopies between maps of orthogonal `G`-spectra

The cylinder `X ∧ I₊` and its ends, the description of homotopies and `G`-homotopies as paths of
maps, the laws of an equivalence relation, and examples: the identity of the sphere spectrum is not
null-homotopic, and two `C₂`-maps that are homotopic but not `C₂`-homotopic.
-/

namespace OrthogonalGSpectrum.CylinderHomotopySanity

open CategoryTheory SpectrumSmashPlus CylinderHomotopyModels

universe u

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-! ### The cylinder and its ends -/

/-- The level `n` of the cylinder is `Xₙ ∧ I₊`, and the end at `t` is `x ↦ x ∧ t` there. -/
theorem cylinderEnd_apply (X : OrthogonalGSpectrum.{u} G) (t : unitInterval) (n : ℕ)
    (x : X.obj.V.X n) :
    (cylinderEnd X t).f n x =
      SmashProduct.mk (X.obj.V.base n) (plusBase (ULift.{u} unitInterval)) x
        (Sum.inl (ULift.up t)) :=
  rfl

/-- The cylinder on the underlying orthogonal spectrum is the spectrum `X ∧ A₊` of the models, at
`A = I`. -/
theorem cylinder_obj_V (X : OrthogonalGSpectrum.{u} G) :
    (cylinder X).obj.V = smashO X.obj.V (TopCat.of (ULift.{u} unitInterval)) :=
  rfl

/-- Every point of the cylinder is the base point or some `x ∧ t`. -/
theorem exists_cylinderEnd_apply_eq (X : OrthogonalGSpectrum.{u} G) (n : ℕ)
    (p : (cylinder X).obj.V.X n) :
    p = (cylinder X).obj.V.base n ∨ ∃ t x, (cylinderEnd X t).f n x = p := by
  induction p using Quot.inductionOn with
  | h q =>
    obtain ⟨x, t | t⟩ := q
    · exact Or.inr ⟨t.down, x, rfl⟩
    · exact Or.inl (smash_sound (Or.inr rfl) (Or.inl rfl))

/-- Different times give different points `x ∧ s ≠ x ∧ t`, unless `x` is the base point. -/
theorem cylinderEnd_apply_ne (X : OrthogonalGSpectrum.{u} G) {s t : unitInterval} (hst : s ≠ t)
    {n : ℕ} {x : X.obj.V.X n} (hx : x ≠ X.obj.V.base n) :
    (cylinderEnd X s).f n x ≠ (cylinderEnd X t).f n x :=
  smash_mk_inl_ne hx fun h => hst (congrArg ULift.down h)

/-- The group `G` acts on the cylinder through `X` alone: `g (x ∧ t) = g x ∧ t`. -/
theorem cylinder_ρ_cylinderEnd (X : OrthogonalGSpectrum.{u} G) (g : G) (t : unitInterval) :
    cylinderEnd X t ≫ (cylinder X).obj.ρ g = X.obj.ρ g ≫ cylinderEnd X t :=
  rfl

/-- The orthogonal groups act on the cylinder through `X` alone: `A (x ∧ t) = A x ∧ t`. -/
theorem cylinder_act_cylinderEnd (X : OrthogonalGSpectrum.{u} G) (t : unitInterval) (n : ℕ)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : X.obj.V.X n) :
    (cylinder X).obj.V.act n A ((cylinderEnd X t).f n x) =
      (cylinderEnd X t).f n (X.obj.V.act n A x) :=
  rfl

/-- The structure maps of the cylinder are those of `X`: `σ(x ∧ t, v) = σ(x, v) ∧ t`. -/
theorem cylinder_σ_cylinderEnd (X : OrthogonalGSpectrum.{u} G) (t : unitInterval) (n m k : ℕ)
    (h : n + m = k) (x : X.obj.V.X n) (v : OnePoint (Fin m → ℝ)) :
    (cylinder X).obj.V.σ n m k h ((cylinderEnd X t).f n x) v =
      (cylinderEnd X t).f k (X.obj.V.σ n m k h x v) :=
  rfl

/-! ### Homotopies pointwise and as paths of maps -/

/-- A homotopy from `f` to `g` is a map `h` of the cylinder with `h (x ∧ 0) = f x` and
`h (x ∧ 1) = g x`. -/
theorem mem_homotopies_fst_iff {X Y : OrthogonalGSpectrum.{u} G} (f g : X.obj.V ⟶ Y.obj.V)
    (h : (cylinder X).obj.V ⟶ Y.obj.V) :
    h ∈ (homotopies f g).1 ↔ ∀ n x,
      h.f n (SmashProduct.mk (X.obj.V.base n) (Sum.inr PUnit.unit) x (Sum.inl (ULift.up 0))) =
          f.f n x ∧
        h.f n (SmashProduct.mk (X.obj.V.base n) (Sum.inr PUnit.unit) x (Sum.inl (ULift.up 1))) =
          g.f n x :=
  ⟨fun hh n x => ⟨congrArg (fun φ : X.obj.V ⟶ Y.obj.V => φ.f n x) hh.1,
      congrArg (fun φ : X.obj.V ⟶ Y.obj.V => φ.f n x) hh.2⟩,
    fun hh => ⟨OrthogonalSpectrum.hom_ext (funext fun n => funext fun x => (hh n x).1),
      OrthogonalSpectrum.hom_ext (funext fun n => funext fun x => (hh n x).2)⟩⟩

/-- A `G`-homotopy from `f` to `g` is a `G`-map `h` of the cylinder with `h (x ∧ 0) = f x` and
`h (x ∧ 1) = g x`. -/
theorem mem_homotopies_snd_iff {X Y : OrthogonalGSpectrum.{u} G} (f g : X.obj.V ⟶ Y.obj.V)
    (h : cylinder X ⟶ Y) :
    h ∈ (homotopies f g).2 ↔ ∀ n x,
      h.hom.hom.f n
          (SmashProduct.mk (X.obj.V.base n) (Sum.inr PUnit.unit) x (Sum.inl (ULift.up 0))) =
          f.f n x ∧
        h.hom.hom.f n
          (SmashProduct.mk (X.obj.V.base n) (Sum.inr PUnit.unit) x (Sum.inl (ULift.up 1))) =
          g.f n x :=
  ⟨fun hh n x => ⟨congrArg (fun φ : X.obj.V ⟶ Y.obj.V => φ.f n x) hh.1,
      congrArg (fun φ : X.obj.V ⟶ Y.obj.V => φ.f n x) hh.2⟩,
    fun hh => ⟨OrthogonalSpectrum.hom_ext (funext fun n => funext fun x => (hh n x).1),
      OrthogonalSpectrum.hom_ext (funext fun n => funext fun x => (hh n x).2)⟩⟩

/-- The underlying map of a `G`-homotopy is a homotopy. -/
theorem hom_mem_homotopies_fst {X Y : OrthogonalGSpectrum.{u} G} {f g : X.obj.V ⟶ Y.obj.V}
    {h : cylinder X ⟶ Y} (hh : h ∈ (homotopies f g).2) : h.hom.hom ∈ (homotopies f g).1 :=
  hh

/-- A `G`-homotopy joins `G`-maps only: its two ends commute with `G`. -/
theorem comm_of_mem_homotopies_snd {X Y : OrthogonalGSpectrum.{u} G} {f g : X.obj.V ⟶ Y.obj.V}
    {h : cylinder X ⟶ Y} (hh : h ∈ (homotopies f g).2) (γ : G) :
    X.obj.ρ γ ≫ f = f ≫ Y.obj.ρ γ ∧ X.obj.ρ γ ≫ g = g ≫ Y.obj.ρ γ := by
  have e (t : unitInterval) : X.obj.ρ γ ≫ cylinderEnd X t ≫ h.hom.hom =
      (cylinderEnd X t ≫ h.hom.hom) ≫ Y.obj.ρ γ :=
    congrArg (cylinderEnd X t ≫ ·) (h.hom.comm γ)
  rw [← hh.1, ← hh.2]
  exact ⟨e 0, e 1⟩

/-- There is a homotopy from `f` to `g` exactly when a path of maps `φ_t : X → Y`, continuous in
`(t, x)` at each level, joins `f` to `g`. -/
theorem nonempty_homotopies_fst_iff {X Y : OrthogonalGSpectrum.{u} G} (f g : X.obj.V ⟶ Y.obj.V) :
    (homotopies f g).1.Nonempty ↔ ∃ φ : unitInterval → (X.obj.V ⟶ Y.obj.V),
      (∀ n, Continuous fun p : unitInterval × X.obj.V.X n => (φ p.1).f n p.2) ∧
        φ 0 = f ∧ φ 1 = g := by
  constructor
  · rintro ⟨h, h₀, h₁⟩
    exact ⟨fun t => cylinderEnd X t ≫ h, fun n => (h.continuous_f n).comp
      (continuous_quot_mk.comp (continuous_snd.prodMk
        (continuous_inl.comp (continuous_uliftUp.comp continuous_fst)))), h₀, h₁⟩
  · rintro ⟨φ, hφ, h₀, h₁⟩
    exact ⟨lift (hG := locallyCompactSpace_orthogonalGroup)
      (fun a : TopCat.of (ULift.{u} unitInterval) => φ a.down) fun n =>
        (hφ n).comp ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd),
      (OrthogonalSpectrum.hom_ext rfl).trans h₀, (OrthogonalSpectrum.hom_ext rfl).trans h₁⟩

/-- There is a `G`-homotopy from `f` to `g` exactly when a path of `G`-maps `φ_t : X → Y`,
continuous in `(t, x)` at each level, joins `f` to `g`. -/
theorem nonempty_homotopies_snd_iff {X Y : OrthogonalGSpectrum.{u} G} (f g : X.obj.V ⟶ Y.obj.V) :
    (homotopies f g).2.Nonempty ↔ ∃ φ : unitInterval → (X ⟶ Y),
      (∀ n, Continuous fun p : unitInterval × X.obj.V.X n => (φ p.1).hom.hom.f n p.2) ∧
        (φ 0).hom.hom = f ∧ (φ 1).hom.hom = g := by
  constructor
  · rintro ⟨h, h₀, h₁⟩
    exact ⟨fun t => ObjectProperty.homMk ⟨cylinderEnd X t ≫ h.hom.hom, fun γ =>
        congrArg (cylinderEnd X t ≫ ·) (h.hom.comm γ)⟩, fun n => (h.hom.hom.continuous_f n).comp
      (continuous_quot_mk.comp (continuous_snd.prodMk
        (continuous_inl.comp (continuous_uliftUp.comp continuous_fst)))), h₀, h₁⟩
  · rintro ⟨φ, hφ, h₀, h₁⟩
    refine ⟨ObjectProperty.homMk ⟨lift (hG := locallyCompactSpace_orthogonalGroup)
      (fun a : TopCat.of (ULift.{u} unitInterval) => (φ a.down).hom.hom) fun n =>
        (hφ n).comp ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd),
      fun γ => OrthogonalSpectrum.hom_ext (funext fun n => funext (Quot.ind fun q => ?_))⟩,
      (OrthogonalSpectrum.hom_ext rfl).trans h₀, (OrthogonalSpectrum.hom_ext rfl).trans h₁⟩
    obtain ⟨x, a | a⟩ := q
    · exact congrArg (fun ψ : X.obj.V ⟶ Y.obj.V => ψ.f n x) ((φ a.down).hom.comm γ)
    · exact ((Y.obj.ρ γ).f_base n).symm

/-! ### The laws of an equivalence relation -/

/-- The identity of the cylinder is a homotopy from the end `i₀` to the end `i₁`. -/
theorem id_mem_homotopies_fst (X : OrthogonalGSpectrum.{u} G) :
    𝟙 (cylinder X).obj.V ∈ (homotopies (cylinderEnd X 0) (cylinderEnd X 1)).1 :=
  ⟨rfl, rfl⟩

/-- The identity of the cylinder is a `G`-homotopy from the end `i₀` to the end `i₁`. -/
theorem id_mem_homotopies_snd (X : OrthogonalGSpectrum.{u} G) :
    𝟙 (cylinder X) ∈ (homotopies (cylinderEnd X 0) (cylinderEnd X 1)).2 :=
  ⟨rfl, rfl⟩

/-- Homotopic maps need not be equal: on a spectrum with a point other than the base point the two
ends of the cylinder are different maps, and the identity of the cylinder is a homotopy between
them. -/
theorem exists_ne_mem_homotopies_fst (X : OrthogonalGSpectrum.{u} G) {n : ℕ} {x : X.obj.V.X n}
    (hx : x ≠ X.obj.V.base n) :
    ∃ f g : X.obj.V ⟶ (cylinder X).obj.V, f ≠ g ∧ 𝟙 (cylinder X).obj.V ∈ (homotopies f g).1 :=
  ⟨cylinderEnd X 0, cylinderEnd X 1, fun h => cylinderEnd_apply_ne X zero_ne_one hx
    (congrArg (fun φ : X.obj.V ⟶ (cylinder X).obj.V => φ.f n x) h), id_mem_homotopies_fst X⟩

/-- A homotopy has one source and one target: the sets of homotopies of different pairs of maps
are disjoint. -/
theorem eq_of_mem_homotopies_fst {X Y : OrthogonalGSpectrum.{u} G} {f g f' g' : X.obj.V ⟶ Y.obj.V}
    {h : (cylinder X).obj.V ⟶ Y.obj.V} (hh : h ∈ (homotopies f g).1)
    (hh' : h ∈ (homotopies f' g').1) : f = f' ∧ g = g' :=
  ⟨hh.1.symm.trans hh'.1, hh.2.symm.trans hh'.2⟩

/-- A `G`-homotopy has one source and one target. -/
theorem eq_of_mem_homotopies_snd {X Y : OrthogonalGSpectrum.{u} G} {f g f' g' : X.obj.V ⟶ Y.obj.V}
    {h : cylinder X ⟶ Y} (hh : h ∈ (homotopies f g).2) (hh' : h ∈ (homotopies f' g').2) :
    f = f' ∧ g = g' :=
  ⟨hh.1.symm.trans hh'.1, hh.2.symm.trans hh'.2⟩

/-- Every map is homotopic to itself, by the homotopy `x ∧ t ↦ f x`. -/
theorem proj_comp_mem_homotopies {X Y : OrthogonalGSpectrum.{u} G} (f : X.obj.V ⟶ Y.obj.V) :
    proj X.obj.V (TopCat.of (ULift.{u} unitInterval)) ≫ f ∈ (homotopies f f).1 :=
  ⟨rfl, rfl⟩

/-- Every `G`-map is `G`-homotopic to itself. -/
theorem homotopies_snd_self_nonempty {X Y : OrthogonalGSpectrum.{u} G} (f : X ⟶ Y) :
    (homotopies f.hom.hom f.hom.hom).2.Nonempty :=
  (nonempty_homotopies_snd_iff _ _).2 ⟨fun _ => f, fun n =>
    (f.hom.hom.continuous_f n).comp continuous_snd, rfl, rfl⟩

/-- Homotopy is symmetric. -/
theorem homotopies_fst_symm {X Y : OrthogonalGSpectrum.{u} G} {f g : X.obj.V ⟶ Y.obj.V}
    (h : (homotopies f g).1.Nonempty) : (homotopies g f).1.Nonempty := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := (nonempty_homotopies_fst_iff f g).1 h
  exact (nonempty_homotopies_fst_iff g f).2 ⟨fun t => φ (unitInterval.symm t), fun n =>
    (hφ n).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    (congrArg φ unitInterval.symm_zero).trans h₁, (congrArg φ unitInterval.symm_one).trans h₀⟩

/-- `G`-homotopy is symmetric. -/
theorem homotopies_snd_symm {X Y : OrthogonalGSpectrum.{u} G} {f g : X.obj.V ⟶ Y.obj.V}
    (h : (homotopies f g).2.Nonempty) : (homotopies g f).2.Nonempty := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := (nonempty_homotopies_snd_iff f g).1 h
  exact (nonempty_homotopies_snd_iff g f).2 ⟨fun t => φ (unitInterval.symm t), fun n =>
    (hφ n).comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
    (congrArg (fun ψ : X ⟶ Y => ψ.hom.hom) (congrArg φ unitInterval.symm_zero)).trans h₁,
    (congrArg (fun ψ : X ⟶ Y => ψ.hom.hom) (congrArg φ unitInterval.symm_one)).trans h₀⟩

/-- Homotopy is transitive. -/
theorem homotopies_fst_trans {X Y : OrthogonalGSpectrum.{u} G} {f g k : X.obj.V ⟶ Y.obj.V}
    (h : (homotopies f g).1.Nonempty) (h' : (homotopies g k).1.Nonempty) :
    (homotopies f k).1.Nonempty := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := (nonempty_homotopies_fst_iff f g).1 h
  obtain ⟨ψ, hψ, k₀, k₁⟩ := (nonempty_homotopies_fst_iff g k).1 h'
  exact (nonempty_homotopies_fst_iff f k).2 ⟨concat φ ψ, fun n =>
    continuous_concat (fun (χ : X.obj.V ⟶ Y.obj.V) x => χ.f n x) (hφ n) (hψ n) (h₁.trans k₀.symm),
    (concat_zero φ ψ).trans h₀, (concat_one φ ψ).trans k₁⟩

/-- `G`-homotopy is transitive. -/
theorem homotopies_snd_trans {X Y : OrthogonalGSpectrum.{u} G} {f g k : X.obj.V ⟶ Y.obj.V}
    (h : (homotopies f g).2.Nonempty) (h' : (homotopies g k).2.Nonempty) :
    (homotopies f k).2.Nonempty := by
  obtain ⟨φ, hφ, h₀, h₁⟩ := (nonempty_homotopies_snd_iff f g).1 h
  obtain ⟨ψ, hψ, k₀, k₁⟩ := (nonempty_homotopies_snd_iff g k).1 h'
  exact (nonempty_homotopies_snd_iff f k).2 ⟨concat φ ψ, fun n =>
    continuous_concat (fun (χ : X ⟶ Y) x => χ.hom.hom.f n x) (hφ n) (hψ n)
      (ObjectProperty.hom_ext _ (Action.hom_ext _ _ (h₁.trans k₀.symm))),
    (congrArg (fun χ : X ⟶ Y => χ.hom.hom) (concat_zero φ ψ)).trans h₀,
    (congrArg (fun χ : X ⟶ Y => χ.hom.hom) (concat_one φ ψ)).trans k₁⟩

/-! ### Examples -/

/-- The identity of the sphere spectrum, with any group acting trivially, is not homotopic to the
constant map: at level `0` a homotopy would be a path in `S⁰` from `0` to the base point. -/
theorem homotopies_id_zeroHom_sphere :
    (homotopies (X := WirthmullerSanity.sphereK G) (Y := WirthmullerSanity.sphereK G) (𝟙 sphere)
      (zeroHom sphere sphere)).1 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun h hh => zeroPt_ne_base ?_
  have : DiscreteTopology ((WirthmullerSanity.sphereK G).obj.V.X 0) :=
    discreteTopology_sphereZero
  have hc : Continuous fun t : unitInterval =>
      h.f 0 ((cylinderEnd (WirthmullerSanity.sphereK G) t).f 0 zeroPt) :=
    (h.continuous_f 0).comp (continuous_quot_mk.comp (continuous_const.prodMk
      (continuous_inl.comp continuous_uliftUp)))
  have e := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  exact (congrArg (fun φ : sphere ⟶ sphere => φ.f 0 zeroPt) hh.1).symm.trans
    (e.trans (congrArg (fun φ : sphere ⟶ sphere => φ.f 0 zeroPt) hh.2))

/-- Two `C₂`-maps that are homotopic but not `C₂`-homotopic: `x ↦ x ∧ 1` and `x ↦ x ∧ (-1)` from
the sphere spectrum, with the trivial action, to `𝕊 ∧ (ℂ ∖ {0})₊`, where `C₂` conjugates. The
half circle `x ∧ t ↦ x ∧ e^{πit}` is a homotopy, while a `C₂`-homotopy would be a path of real
points of `ℂ ∖ {0}` from `1` to `-1`. -/
theorem homotopies_inclOne_inclNegOne :
    arcHomotopy ∈ (homotopies inclOne.hom.hom inclNegOne.hom.hom).1 ∧
      (homotopies inclOne.hom.hom inclNegOne.hom.hom).2 = ∅ := by
  refine ⟨⟨incl_zero_comp_arcHomotopy, incl_one_comp_arcHomotopy⟩,
    Set.eq_empty_of_forall_notMem fun h hh => ?_⟩
  refine no_fixed_path
    (fun t => h.hom.hom.f 0 ((cylinderEnd (WirthmullerSanity.sphereK ℤˣ) t).f 0 zeroPt))
    ((h.hom.hom.continuous_f 0).comp (continuous_quot_mk.comp (continuous_const.prodMk
      (continuous_inl.comp continuous_uliftUp)))) (fun t => ?_)
    (congrArg (fun φ : sphere ⟶ twisted.obj.V => φ.f 0 zeroPt) hh.1)
    (congrArg (fun φ : sphere ⟶ twisted.obj.V => φ.f 0 zeroPt) hh.2)
  exact (congrArg (fun φ : (cylinder (WirthmullerSanity.sphereK ℤˣ)).obj.V ⟶ twisted.obj.V =>
    φ.f 0 ((cylinderEnd (WirthmullerSanity.sphereK ℤˣ) t).f 0 zeroPt)) (h.hom.comm (-1))).symm

end OrthogonalGSpectrum.CylinderHomotopySanity
