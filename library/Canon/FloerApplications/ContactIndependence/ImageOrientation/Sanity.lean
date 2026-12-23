/-
Tests of images of systems of orientations.
-/
import Canon.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOnAllPaths
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.PointStrips
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.Links2.KnotHomology.PlaneOrientation

/-!
# Tests for `Canon.FloerApplications.ContactIndependence.ImageOrientation`

* Existence and uniqueness: under every diffeomorphism a system has an image, for every path that is
  the image of one of its own at the times of the unit interval, and two images of it give every
  framing over every class the same sign.
* The identity makes the images of a system those that agree with it at the path, no others; images
  can be inverted and composed.
* One path of structures is enough: in a Heegaard diagram two images of one system agree at every
  nearly symmetric path, and under the identity the images are the systems that agree with the given
  one at all of them.  The structures that are compared there are almost complex.
* The signed counts of discs of a system are those of its image.
* Example: the line and the circle in the plane have a system of orientations, and the quarter turn
  carries it to one for the turned line and circle.
* Non-example: between the line and the circle joined by a bigon a system is not its own image once
  its orientation is changed at one of the two crossings; the sign of the bigon differs.
* Value in dimension zero: every system of a point is the image of every other.
* Non-examples: no system is an image for a path that is not one of its own, nor under the complex
  conjugation of the plane, which does not carry the complex structure to itself.
-/

noncomputable section

namespace FarFloer.ContactIndependence.ImageOrientationSanity

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherProofs.ContactClass
open FloerAnalysis.Orientation (changeAtGenerators)
open FarFloer.Sutured (classImage intersectionImage isOver_pushRep pushRep pushRep_pushRep_symm
  image_symm_eq)

section General

variable {d : ℕ} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [TopologicalSpace X''] [ChartedSpace (Fin d → ℂ) X'']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'']
  {𝒥 𝒥₁ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'')}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {Tα'' Tβ'' : Set X''}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Ψ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X''}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {J'' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X''} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation 𝒥' Tα' Tβ'} {o'' : CoherentOrientation 𝒥'' Tα'' Tβ''}

/-- A system of orientations for a path is one for every path that agrees with it on the unit
interval. -/
theorem exists_system_of_eqOn {J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ 𝒥)
    (h : EqOn J₁ J (Icc 0 1)) (o : CoherentOrientation 𝒥 Tα Tβ) :
    ∃ o₁ : CoherentOrientation {J₁} Tα Tβ, ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄
      (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X) (b : StripBorder d),
        o₁.sign φ J₁ r b = o.sign φ J r b := by
  have hop := Signs.operator_congr_path h
  refine ⟨{
    sign := fun x y φ _ r b => o.sign φ J r b
    sign_eq_one_or := ?_
    sign_mul_relSign := ?_
    sign_transport := ?_
    sign_reframe := ?_
    sign_glue := ?_
    sign_sphereSum := ?_ }, fun _ _ _ _ _ => rfl⟩
  · rintro x y φ K r b rfl hr hb
    exact o.sign_eq_one_or φ J r b hJ hr (hop r ▸ hb)
  · rintro x y φ K r b b' rfl hr hb hb'
    rw [hop r] at hb hb' ⊢
    exact o.sign_mul_relSign φ J r b b' hJ hr hb hb'
  · intro x y φ L r b b' σ hL _ hr hb hb' hσ
    have h0 : L 0 = J₁ := (hL 0 (left_mem_Icc.2 zero_le_one)).1
    have h1 : L 1 = J₁ := (hL 1 (right_mem_Icc.2 zero_le_one)).1
    rw [h0, hop] at hb
    rw [h1, hop] at hb'
    exact o.sign_transport φ (fun _ => J) r b b' σ (fun τ hτ => ⟨hJ, (hL τ hτ).2⟩)
      continuousOn_const hr hb hb' (Orientation.transportSign_congr (fun τ hτ _ _ => by
        rw [show L τ = J₁ from (hL τ hτ).1, hop]) hσ)
  · rintro x y φ K r q b rfl hr hq hmap hre hb
    simp only [hop] at hre hb
    exact o.sign_reframe φ J r q b hJ hr hq hmap hre hb
  · rintro x y z φ φ' K r r' b b' R rfl hr hr' hs hs' hf hb hb'
    rw [hop] at hb hb'
    exact o.sign_glue φ φ' J r r' b b' R hJ hr hr' hs hs' hf hb hb'
  · rintro x y φ φ' K r r' b n M p v Q rfl hr hr' hS hQ hb hb'
    rw [hop] at hb hb'
    have hp : ∀ k, (p k).1 ∈ Icc (0 : ℝ) 1 := fun k => by
      obtain ⟨S, c, ρ, hs, hk, -⟩ := hS.exists_sphere
      exact Ioo_subset_Icc_self (hs.2.1 _ (hk k).le).1
    exact o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr'
      { hS with
        almostComplex := fun s hs => h hs ▸ hS.almostComplex s hs
        map_complexStructure := fun q hq => h hq.1 ▸ hS.map_complexStructure q hq
        apply_complexStructure := fun k => h (hp k) ▸ hS.apply_complexStructure k
        operator_comp := fun ξ hξ => by rw [← hop, ← hop]; exact hS.operator_comp ξ hξ } hQ hb hb'

/-- Existence for a given path: the diffeomorphism need only carry `J` to `J'` at the times of the
unit interval. -/
theorem exists_isImageOrientation_of_intertwines [T2Space X] (o : CoherentOrientation 𝒥 Tα Tβ)
    (hJ : J ∈ 𝒥) (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin d → ℂ),
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (J s x v) =
        J' s (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v)) :
    ∃ o' : CoherentOrientation {J'} (Φ '' Tα) (Φ '' Tβ), IsImageOrientation Φ J J' o o' := by
  classical
  have hi : Intertwines Φ J fun t => if t ∈ Icc (0 : ℝ) 1 then J' t else carriedPath Φ J t :=
    fun t x v => by
      show _ = (if t ∈ Icc (0 : ℝ) 1 then J' t else carriedPath Φ J t) (Φ x) _
      split_ifs with ht
      exacts [h t ht x v, intertwines_carriedPath Φ J t x v]
  have hJ₁ : EqOn (carriedPath Φ.symm J') J (Icc 0 1) := fun s hs => by
    have key := congrFun (carriedPath_eq hi.symm) s
    refine (funext fun y => ?_ : carriedPath Φ.symm J' s = carriedPath Φ.symm _ s).trans key
    simp only [carriedPath, NearlySymmetricTransport.transport, if_pos hs]
    rfl
  obtain ⟨o₁, ho₁⟩ := exists_system_of_eqOn hJ hJ₁ o
  obtain ⟨o', ho'⟩ := exists_agreeAlong_of_mapsTo (Φ := Φ) (𝒦 := {J'}) rfl rfl
    (fun K hK => mem_singleton_iff.1 hK ▸ hac)
    (fun K hK => mem_singleton_iff.2 (congrArg _ (mem_singleton_iff.1 hK))) o₁
  refine ⟨o', rfl, rfl, rfl, hJ, rfl, h, fun x y x' y' φ φ' r b hr hr' hb => ?_⟩
  exact (ho' J' rfl φ φ' r b hr hr' ((Signs.operator_congr_path hJ₁ r).symm ▸ hb)).trans
    (ho₁ φ r b)

/-- Existence: a system has an image under every diffeomorphism, for every one of its paths. -/
theorem exists_isImageOrientation [T2Space X] (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥) (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    ∃ (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')
      (o' : CoherentOrientation {J'} (Φ '' Tα) (Φ '' Tβ)), IsImageOrientation Φ J J' o o' :=
  ⟨carriedPath Φ J, exists_isImageOrientation_of_intertwines o hJ
    (isAlmostComplexPath_of_intertwines (intertwines_carriedPath Φ J) hac)
    fun s _ => intertwines_carriedPath Φ J s⟩

/-- The sign that the image gives to a representative is that of its preimage. -/
theorem sign_eq_preimage (h : IsImageOrientation Φ J J' o o') {x' y' : ↥(Tα' ∩ Tβ')}
    (φ' : WhitneyClass Tα' Tβ' (x' : X') y') {r' : StripRep d X'} (hr' : r'.IsOver φ')
    {b : StripBorder d}
    (hb : b.IsFraming (r'.operator J') (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ' J' r' b = o.sign
      (x := intersectionImage (image_symm_eq h.image_lower) (image_symm_eq h.image_upper) x')
      (y := intersectionImage (image_symm_eq h.image_lower) (image_symm_eq h.image_upper) y')
      (classImage (image_symm_eq h.image_lower) (image_symm_eq h.image_upper) rfl rfl φ') J
      (pushRep Φ.symm r') b := by
  have e : imageRep Φ rfl (pushRep Φ.symm r') = r' := pushRep_pushRep_symm r'
  have key := h.sign_eq
    (x := intersectionImage (image_symm_eq h.image_lower) (image_symm_eq h.image_upper) x')
    (y := intersectionImage (image_symm_eq h.image_lower) (image_symm_eq h.image_upper) y')
    (classImage (image_symm_eq h.image_lower) (image_symm_eq h.image_upper) rfl rfl φ') φ'
    (pushRep Φ.symm r') b (isOver_pushRep _ _ rfl rfl hr') (e.symm ▸ hr')
    (by rw [← operator_imageRep h.intertwines, e]; exact hb)
  rwa [e] at key

/-- Uniqueness: two images of one system give every framing over every class the same sign. -/
theorem sign_eq_of_isImageOrientation {𝒥₁' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
    {o₁' : CoherentOrientation 𝒥₁' Tα' Tβ'} (h : IsImageOrientation Φ J J' o o')
    (h₁ : IsImageOrientation Φ J J' o o₁') {x' y' : ↥(Tα' ∩ Tβ')}
    (φ' : WhitneyClass Tα' Tβ' (x' : X') y') {r' : StripRep d X'} (hr' : r'.IsOver φ')
    {b : StripBorder d}
    (hb : b.IsFraming (r'.operator J') (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ' J' r' b = o₁'.sign φ' J' r' b := by
  rw [sign_eq_preimage h φ' hr' hb, sign_eq_preimage h₁ φ' hr' hb]

/-- Images can be inverted. -/
theorem isImageOrientation_symm (h : IsImageOrientation Φ J J' o o') :
    IsImageOrientation Φ.symm J' J o' o where
  dim_eq := rfl
  image_lower := image_symm_eq h.image_lower
  image_upper := image_symm_eq h.image_upper
  mem := h.mem'
  mem' := h.mem
  intertwines s hs y w := by
    classical
    -- outside the unit interval the path does not matter
    have hi : Intertwines Φ J fun t => if t ∈ Icc (0 : ℝ) 1 then J' t else carriedPath Φ J t :=
      fun t x v => by
        show _ = (if t ∈ Icc (0 : ℝ) 1 then J' t else carriedPath Φ J t) (Φ x) _
        split_ifs with ht
        exacts [h.intertwines t ht x v, intertwines_carriedPath Φ J t x v]
    have key := hi.symm s y w
    simp only [if_pos hs] at key
    exact key
  sign_eq x' y' x y φ' φ r' b hr' hr hb := by
    have e : imageRep Φ rfl (pushRep Φ.symm r') = r' := pushRep_pushRep_symm r'
    have key := h.sign_eq φ φ' (pushRep Φ.symm r') b hr (e.symm ▸ hr')
      (by rw [← operator_imageRep h.intertwines, e]; exact hb)
    rw [e] at key
    exact key.symm

/-- Images compose. -/
theorem isImageOrientation_trans (h : IsImageOrientation Φ J J' o o')
    (h' : IsImageOrientation Ψ J' J'' o' o'') : IsImageOrientation (Φ.trans Ψ) J J'' o o'' where
  dim_eq := rfl
  image_lower := (image_comp Ψ Φ Tα).trans (h.image_lower ▸ h'.image_lower)
  image_upper := (image_comp Ψ Φ Tβ).trans (h.image_upper ▸ h'.image_upper)
  mem := h.mem
  mem' := h'.mem'
  intertwines s hs x v := by
    have hc : ∀ w, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ.trans Ψ) x w =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Ψ (Φ x)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x w) := fun w => DFunLike.congr_fun
      (mfderiv_comp x (Ψ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) x)) w
    exact (hc _).trans ((congrArg _ (h.intertwines s hs x v)).trans
      ((h'.intertwines s hs _ _).trans (congrArg (J'' s (Ψ (Φ x))) (hc v).symm)))
  sign_eq x y x'' y'' φ φ'' r b hr hr'' hb := by
    have e : imageRep (Φ.trans Ψ) rfl r = imageRep Ψ rfl (imageRep Φ rfl r) := pushRep_trans r
    have hr' : (imageRep Φ rfl r).IsOver (classImage h.image_lower h.image_upper rfl rfl φ) :=
      isOver_pushRep h.image_lower h.image_upper rfl rfl hr
    rw [e] at hr'' ⊢
    exact (h'.sign_eq (x := intersectionImage h.image_lower h.image_upper x)
      (y := intersectionImage h.image_lower h.image_upper y) _ φ'' _ b hr' hr''
      (by rw [operator_imageRep h.intertwines]; exact hb)).trans (h.sign_eq φ _ r b hr hr' hb)

/-- The images of a system under the identity are the systems that agree with it at the path. -/
theorem isImageOrientation_refl_iff [T2Space X] {o₁ : CoherentOrientation 𝒥₁ Tα Tβ} (hJ : J ∈ 𝒥)
    (hJ₁ : J ∈ 𝒥₁) :
    IsImageOrientation (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) J J o o₁ ↔
      ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y) (r : StripRep d X)
        (b : StripBorder d), r.IsOver φ →
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
          o₁.sign φ J r b = o.sign φ J r b := by
  refine ⟨fun h x y φ r b hr hb => ?_, isImageOrientation_refl_of_sign_eq hJ hJ₁⟩
  have h₀ : IsImageOrientation (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) J J o o :=
    isImageOrientation_refl_of_sign_eq hJ hJ fun _ _ _ _ _ _ _ => rfl
  exact sign_eq_of_isImageOrientation h h₀ φ hr hb

/-- No system is an image for a path that is none of its own. -/
theorem not_isImageOrientation_of_notMem (h : J' ∉ 𝒥') : ¬ IsImageOrientation Φ J J' o o' :=
  fun h' => h h'.mem'

/-- A system and its image count rigid discs with the same signs: the signed counts of the classes
in `C` are those of the image classes. -/
theorem signedCount_eq_of_isImageOrientation (h : IsImageOrientation Φ J J' o o')
    (hi : Intertwines Φ J J') {x y : ↥(Tα ∩ Tβ)} {C : WhitneyClass Tα Tβ (x : X) y → Prop}
    {C' : WhitneyClass Tα' Tβ' (Φ x) (Φ y) → Prop}
    (hC : ∀ φ, C' (classImage h.image_lower h.image_upper rfl rfl φ) ↔ C φ) :
    o'.signedCount J' (intersectionImage h.image_lower h.image_upper x)
      (intersectionImage h.image_lower h.image_upper y) C' = o.signedCount J x y C :=
  signedCount_eq_of_sign_eq h.image_lower h.image_upper h.mem h.mem' hi
    (fun φ r b hr hb => h.sign_eq φ _ r b hr
      (isOver_pushRep h.image_lower h.image_upper rfl rfl hr) hb) hC

end General

section Diagram

open FloerAnalysis.Orientation (diagramPaths)
open Supplements.ContactIndependence (sign_eq_of_sign_eq_diagram)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram p}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (D.genus + 1 - 1) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞ X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) X)} {Tα Tβ : Set X}
  {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) X}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯ D.SymProduct}

/-- In a Heegaard diagram the two paths that are compared consist of almost complex structures. -/
theorem isAlmostComplexPath_of_isImageOrientation_diagram {J' : D.StructurePath}
    {o' : D.Orientations} (h : IsImageOrientation Φ J J' o o') :
    IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X)
      (v : Fin (D.genus + 1 - 1) → ℂ), J s x (J s x v) = -v := by
  have hac := FloerAnalysis.Orientation.isAlmostComplexPath_of_mem_diagramPaths D J' h.mem'
  refine ⟨hac, fun s hs x v => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective ?_⟩
  exact (h.intertwines s hs x _).trans ((congrArg _ (h.intertwines s hs x v)).trans
    ((hac.1 s hs _ _).trans (map_neg (mfderiv _ _ Φ x) v).symm))

/-- **One path is enough**: two images of a system that are systems of orientations of a Heegaard
diagram, for one path of structures, agree at every nearly symmetric path of the diagram. -/
theorem sign_eq_of_isImageOrientation_diagram (hg : 0 < D.genus) {J' K : D.StructurePath}
    {o' o₁' : D.Orientations} (h : IsImageOrientation Φ J J' o o')
    (h₁ : IsImageOrientation Φ J J' o o₁') (hK : K ∈ diagramPaths D) {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    {r : StripRep (D.genus + 1 - 1) D.SymProduct} (hr : r.IsOver φ)
    {b : StripBorder (D.genus + 1 - 1)}
    (hb : b.IsFraming (r.operator K) (stripSections _) (stripTargets _) (stripForms _)) :
    CoherentOrientation.sign o' φ K r b = CoherentOrientation.sign o₁' φ K r b :=
  sign_eq_of_sign_eq_diagram hg h.mem' hK hr
    (fun _ => sign_eq_of_isImageOrientation h h₁ φ hr) hb

/-- So under the identity the images of a system of orientations of a diagram, for one nearly
symmetric path, are the systems that agree with it at all these paths. -/
theorem isImageOrientation_diagram_iff (hg : 0 < D.genus) {o o₁ : D.Orientations}
    {J : D.StructurePath} (hJ : J ∈ diagramPaths D) :
    IsImageOrientation (Diffeomorph.refl 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct ∞) J J o o₁ ↔
      ∀ K ∈ diagramPaths D, ∀ ⦃x y : D.Generator⦄ (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) y)
        (r : StripRep (D.genus + 1 - 1) D.SymProduct) (b : StripBorder (D.genus + 1 - 1)),
        r.IsOver φ →
        b.IsFraming (r.operator K) (stripSections _) (stripTargets _) (stripForms _) →
          CoherentOrientation.sign o₁ φ K r b = CoherentOrientation.sign o φ K r b := by
  refine (isImageOrientation_refl_iff hJ hJ).trans
    ⟨fun h K hK x y φ r b hr => sign_eq_of_sign_eq_diagram hg hJ hK hr fun b => h φ r b hr,
      fun h => h J hJ⟩

end Diagram

section Bigon

open HeegaardFloer.PlaneModel
open FloerAnalysis.Orientation (bigonStart bigonEnd existsUnique_sign_bigon)

/-- Non-example: between the line and the circle, whose two crossings are joined by a bigon, the
identity makes of a system the one changed by the signs `η` at the crossings only if these are
equal. -/
theorem isImageOrientation_bigon_iff
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥)
    (η : ↥(realAxisTorus ∩ puncturedCircleTorus) → ℤˣ) :
    IsImageOrientation (Diffeomorph.refl 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) ∞) standardStructure
      standardStructure o (changeAtGenerators o η) ↔ η bigonStart = η bigonEnd := by
  rw [isImageOrientation_refl_iff hJ hJ]
  refine ⟨fun h => ?_, fun h x y φ r b hr hb => ?_⟩
  · obtain ⟨σ, ⟨-, -, u, -, r, b, hr, -, -, -, -, hb, -⟩, -⟩ := existsUnique_sign_bigon o hJ
    have key : ((η bigonStart * η bigonEnd : ℤˣ) : ℤ) * _ = _ := h _ r b hr.1 hb
    rcases Int.units_eq_one_or (η bigonStart * η bigonEnd) with h1 | h1
    · exact (mul_eq_one_iff_eq_inv.1 h1).trans (Int.units_inv_eq_self _)
    · rw [h1] at key
      rcases o.sign_eq_one_or _ _ r b hJ hr.1 hb with h2 | h2 <;> rw [h2] at key <;> simp at key
  · have hall : ∀ z, z = bigonStart ∨ z = bigonEnd := fun z =>
      ((Set.ext_iff.1 realAxisTorus_inter_puncturedCircleTorus z.1).1 z.2).imp
        (fun e => Subtype.ext e) fun e => Subtype.ext e
    have hc : η x * η y = 1 := by
      rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
        simp [h, Int.units_mul_self]
    show ((η x * η y : ℤˣ) : ℤ) * _ = _
    rw [hc, Units.val_one, one_mul]

/-- The quarter turn of the plane. -/
def quarterTurn : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ (Fin 1 → ℂ) :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Fin 1 → ℂ)
    (Units.mk0 Complex.I Complex.I_ne_zero)).toDiffeomorph

/-- **Example.**  The line and the circle have a system of orientations for the complex structure of
the plane, and the quarter turn carries it to one for the turned line and circle. -/
theorem exists_isImageOrientation_quarterTurn :
    ∃ (o : CoherentOrientation ({standardStructure} :
          Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) realAxisTorus puncturedCircleTorus)
      (o' : CoherentOrientation ({standardStructure} :
          Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)))
        (quarterTurn '' realAxisTorus) (quarterTurn '' puncturedCircleTorus)),
      IsImageOrientation quarterTurn standardStructure standardStructure o o' := by
  obtain ⟨o⟩ := Published2.KnotHomologyLemmas.nonempty_coherentOrientation_plane
  refine ⟨o, exists_isImageOrientation_of_intertwines o rfl isAlmostComplexPath_standardStructure
    fun s _ x v => ?_⟩
  have hd : ∀ w : Fin 1 → ℂ, (show Fin 1 → ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      quarterTurn x w) = Complex.I • w := fun w => by
    show ((mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (ContinuousLinearEquiv.smulLeft (R₁ := ℝ)
      (M₁ := Fin 1 → ℂ) (Units.mk0 Complex.I Complex.I_ne_zero)) x :
        (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) w) = _
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  exact (hd _).trans (congrArg (standardStructure s (quarterTurn x)) (hd v)).symm

/-- **Non-example.**  The line and the circle have two systems of orientations of which the second is
not the image of the first under the identity. -/
theorem exists_not_isImageOrientation :
    ∃ o o₁ : CoherentOrientation ({standardStructure} :
        Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) realAxisTorus puncturedCircleTorus,
      ¬ IsImageOrientation (Diffeomorph.refl 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) ∞) standardStructure
        standardStructure o o₁ := by
  classical
  obtain ⟨o⟩ := Published2.KnotHomologyLemmas.nonempty_coherentOrientation_plane
  refine ⟨o, changeAtGenerators o fun z => if z = bigonStart then -1 else 1, fun h => ?_⟩
  have h1 := (isImageOrientation_bigon_iff o rfl _).1 h
  have hne : bigonEnd ≠ bigonStart := fun e => by
    have := congrFun (congrArg Subtype.val e) 0
    norm_num [bigonEnd, bigonStart] at this
  rw [if_pos rfl, if_neg hne] at h1
  exact absurd h1 (by decide)

/-- The complex conjugation of the plane. -/
def planeConj : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ (Fin 1 → ℂ) :=
  (ContinuousLinearEquiv.piCongrRight fun _ : Fin 1 => Complex.conjCLE).toDiffeomorph

/-- Non-example: complex conjugation does not carry the complex structure of the plane to itself, so
under it no system is the image of another for that structure. -/
theorem not_isImageOrientation_conj {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    {Tα Tβ Tα' Tβ' : Set (Fin 1 → ℂ)} (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') :
    ¬ IsImageOrientation planeConj standardStructure standardStructure o o' := fun h => by
  have hd : ∀ v : Fin 1 → ℂ, (show Fin 1 → ℂ from mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ)
      planeConj 0 v) = fun k => starRingEnd ℂ (v k) := fun v => by
    show ((mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (ContinuousLinearEquiv.piCongrRight
      fun _ : Fin 1 => Complex.conjCLE) 0 : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) v) = _
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have key : starRingEnd ℂ (Complex.I * 1) = Complex.I * starRingEnd ℂ 1 :=
    congrFun ((hd _).symm.trans ((h.intertwines 0 (by simp) 0 fun _ => 1).trans
      (congrArg (standardStructure 0 (planeConj 0)) (hd _)))) 0
  have h1 := congrArg Complex.im key
  norm_num at h1

end Bigon

section Point

variable {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X] [Subsingleton X] [TopologicalSpace X']
  [ChartedSpace (Fin 0 → ℂ) X'] [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X'] [Subsingleton X']
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X)} {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X')}
  {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) X'}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- Value in dimension zero: every system of a point is the image of every other. -/
theorem isImageOrientation_point (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin 0 → ℂ), 𝓘(ℝ, Fin 0 → ℂ)⟯ X')
    (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ') (hα : Φ '' Tα = Tα')
    (hβ : Φ '' Tβ = Tβ') (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥') : IsImageOrientation Φ J J' o o' where
  dim_eq := rfl
  image_lower := hα
  image_upper := hβ
  mem := hJ
  mem' := hJ'
  intertwines _ _ _ _ := Subsingleton.elim (α := Fin 0 → ℂ) _ _
  sign_eq x y x' y' φ φ' r b _ _ hb := by
    rw [PointOrientation.operator_eq] at hb
    exact (PointStrips.sign_point o' φ' hJ' _ hb).trans (PointStrips.sign_point o φ hJ r hb).symm

end Point

end FarFloer.ContactIndependence.ImageOrientationSanity

end
