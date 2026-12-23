import Canon.Lemmas.FurtherTheorems.MMMClass.Coefficients
import Canon.Lemmas.StableMappingClass.Kappa.BundleNaturality
import Canon.Lemmas.Surface.FlatTorusExample
import Canon.Lemmas.Surface.TorusType
import Canon.FurtherTheorems.MMMClass
import Canon.StableMappingClass.Kappa.Sanity

/-!
# Tests of the Mumford–Morita–Miller classes of closed surfaces

* The Euler class: at each point of a closed surface of positive genus there is exactly one over
  every ring, and every capping gives it.  Its value on the fibre, marked positively by the boundary
  of the capped surface, is `2 - 2g`; so it is not zero from genus two on.  The Euler class of the
  universal bundle of capped surfaces is its pull-back.
* The classes: exactly one in each degree on every closed surface of genus at least two, none on the
  sphere, the torus and the surfaces that are not compact.  In degree zero it is the constant
  `2 - 2g`.  They restrict to the classes `κᵢ` of a surface with one boundary circle.
* With other coefficients the classes are the images of the integral ones.
-/

noncomputable section

namespace FurtherTheorems.MMMClassSanity

open Set Function groupCohomology CategoryTheory StableMappingClass FurtherTheorems.MMMClass
open scoped Manifold ContDiff

variable {k : Type} [CommRing k] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {x : S} {g : ℕ}

section Euler

variable (k) in
/-- **There is exactly one Euler class** at each point of a closed surface of positive genus. -/
theorem existsUnique_eulerClass (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (o : Manifold.Orientation (𝓡 2) S) (x : S) : ∃! e, IsEulerClass k o x e :=
  existsUnique_isEulerClass k hS hg o x

variable {S₁ : Type} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {f : S₁ → S}
  {cap : Surface.Mod o₁ (∅ : Set S₁) →* Surface.Mod o ({x} : Set S)}

/-- **Every capping gives the Euler class**: the surface with boundary, the gluing and the twist do
not matter. -/
theorem isEulerClass_iff (hS : Surface.IsOfType S g 0 0) (hf : IsGluingOn o₁ o f 0 1)
    (hx : x ∉ range f) (hcap : IsPointedExtensionHom o₁ o x cap f)
    {t : Surface.Mod o₁ (∅ : Set S₁)} (ht : IsLeftBoundaryTwist o₁ t)
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2} :
    IsEulerClass k o x e ↔ IsExtensionClass cap t e :=
  ⟨fun he => he.isExtensionClass hS hf hx hcap ht,
    fun he => ⟨S₁, _, _, _, o₁, f, cap, t, hf, hx, hcap, ht, he⟩⟩

/-- **The link with the universal bundle of capped surfaces**: its Euler class is the pull-back. -/
theorem isVerticalEulerClass_iff (hS : Surface.IsOfType S g 0 0) (hf : IsGluingOn o₁ o f 0 1)
    (hx : x ∉ range f) (hcap : IsPointedExtensionHom o₁ o x cap f)
    {ev : groupCohomology (Rep.trivial ℚ (bundleGroup o₁ o x cap) ℚ) 2} :
    IsVerticalEulerClass o₁ o x cap ev ↔
      ∃ e, IsEulerClass ℚ o x e ∧ ev = groupCohomology.map (bundlePoint o₁ o x cap) (𝟙 _) 2 e := by
  constructor
  · rintro ⟨-, t, e, ht, he, rfl⟩
    exact ⟨e, (isEulerClass_iff hS hf hx hcap ht).2 he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    have h₁ := hf.isOfType_of_disc hS
    have := h₁.t2Space
    have := h₁.compactSpace
    obtain ⟨t, ht⟩ := BoundaryTwistSanity.exists_twist (o := o₁)
      (isPathConnected_boundary_model_of_isOfType h₁).isConnected
    exact ⟨⟨f, hf, hx, hcap⟩, t, e, ht, (isEulerClass_iff hS hf hx hcap ht).1 he, rfl⟩

/-- The homomorphism `ρ` from the surface group is the **positively marked fibre** over the closed
surface glued from `S₁` along `f`: for a collar of the boundary circle of `S₁`, oriented as the
surface, a marking in which the boundary loop is the product of the commutators of the generators,
and a path from `x` in the disc, it sends each word to the push of `x` along its loop. -/
def IsMarkedFibre [T2Space S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (f : C(S₁, S))
    (ρ : Surface.surfaceGroup g →* Surface.Mod o ({x} : Set S)) : Prop :=
  ∃ (b : Circle × Icc (0 : ℝ) 1 → S₁) (hb : Topology.IsEmbedding b)
    (μ : FundamentalGroup S₁ (b (1, ⊥)) ≃* FreeGroup (Fin g ⊕ Fin g)) (δ : Path x (f (b (1, ⊥)))),
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o₁ b ∧
    range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S₁ ∧
    μ (bottomClass hb.continuous rfl) = Surface.surfaceRelator g ∧
    (∀ s, δ s ∈ closure (range f)ᶜ) ∧
    ∀ v, ρ (PresentedGroup.mk _ v) =
      Surface.Mod.pointPush o x BoundarylessManifold.isInteriorPoint
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm
          (FundamentalGroup.map f (b (1, ⊥)) (μ.symm v)))

/-- **The value on the fibre is `2 - 2g`**: the positively marked fibre is the kernel of forgetting
the point, freely up to the relation from genus two on, and the Euler class takes the value `2 - 2g`
on its fundamental cycle. -/
theorem eulerClass_fibre_value (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (hf : IsGluingOn o₁ o f 0 1) (hx : x ∉ range f) (hcap : IsPointedExtensionHom o₁ o x cap f)
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2}
    (he : IsEulerClass k o x e) :
    haveI := hS.t2Space
    ∃ ρ : Surface.surfaceGroup g →* Surface.Mod o ({x} : Set S),
      IsMarkedFibre o₁ ⟨f, hf.1.continuous⟩ ρ ∧ ρ.range = (forgetMarked o {x}).ker ∧
      (2 ≤ g → Injective ρ) ∧
      IsFibreValue (forgetMarked o {x}) e (surfaceChain k _ ρ) (2 - 2 * (g : k)) := by
  have := hS.t2Space
  have := hS.compactSpace
  have h₁ := hf.isOfType_of_disc hS
  have := h₁.t2Space
  have := h₁.compactSpace
  obtain ⟨t, ht⟩ := BoundaryTwistSanity.exists_twist (o := o₁)
    (isPathConnected_boundary_model_of_isOfType h₁).isConnected
  have hc := (isEulerClass_iff hS hf hx hcap ht).1 he
  obtain ⟨b, hb, μ, δ, ρ, y, y', hbo, hr, hμ, hδ, hρ, hy, hy', hm, hrange, hinj⟩ :=
    CappedPushes.exists_pushes h₁ hS hg hf hx hcap ht hc.1 hc.2.2.2.1
  refine ⟨ρ, ⟨b, hb, μ, δ, hbo, hr, hμ, hδ, hρ⟩, hrange, hinj, ?_⟩
  have h := hc.isFibreValue_surfaceChain (p := forgetMarked o {x}) (ι := ρ)
    (fun v => (hrange ▸ mem_range_self v : ρ v ∈ (forgetMarked o {x}).ker)) hy hy' hm
  push_cast at h
  exact h

/-- **The Euler class is not zero** from genus two on, in characteristic zero. -/
theorem eulerClass_ne_zero [IsDomain k] [CharZero k] (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {e : groupCohomology (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2}
    (he : IsEulerClass k o x e) : e ≠ 0 := by
  rintro rfl
  obtain ⟨ρ, h⟩ := he.exists_fibre hS hg
  have h0 : IsFibreValue (k := k) (forgetMarked o ({x} : Set S)) 0 (surfaceChain k _
      ((forgetMarked o {x}).ker.subtype.comp ρ.toMonoidHom)) 0 :=
    ⟨h.1, 0, map_zero _, by rw [map_zero]; exact chainEval_zero _⟩
  exact two_sub_ne_zero hg (h.unique h0)

end Euler

section Classes

variable (k) in
/-- **There is exactly one Mumford–Morita–Miller class** in each degree on a closed surface of genus
at least two, with integral coefficients or others. -/
theorem existsUnique_mmmClass [IsDomain k] [CharZero k] (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (o : Manifold.Orientation (𝓡 2) S) (i : ℕ) : ∃! κ, IsMMMClass k o i κ :=
  existsUnique_isMMMClass k hS hg o i

/-- **In degree zero the class is the constant `2 - 2g`**, the Euler characteristic of the fibre. -/
theorem mmmClass_zero_iff [IsDomain k] [CharZero k] (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {κ : groupCohomology (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) (2 * 0)} :
    IsMMMClass k o 0 κ ↔ ∃ w : cocycles (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) 0,
      π _ 0 w = κ ∧ ∀ y, iCocycles _ 0 w y = 2 - 2 * (g : k) := by
  have key : ∀ {κ}, IsMMMClass k o 0 κ →
      ∃ w : cocycles (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) 0,
        π _ 0 w = κ ∧ ∀ y, iCocycles _ 0 w y = 2 - 2 * (g : k) := by
    rintro _ ⟨g', x, e, T, -, hS', -, hv, -, -, hT, z, w, hz, rfl, hw⟩
    obtain rfl := hS'.genus_unique hS
    refine ⟨w, rfl, fun y => ?_⟩
    rw [Subsingleton.elim y ![]]
    exact (hw ![]).trans (IsFibreValue.unique ⟨hT.1 _, z, hz, rfl⟩ hv)
  refine ⟨key, ?_⟩
  rintro ⟨w, rfl, hw⟩
  obtain ⟨_, h, -⟩ := existsUnique_isMMMClass k hS hg o 0
  obtain ⟨w', rfl, hw'⟩ := key h
  rwa [(ModuleCat.mono_iff_injective (iCocycles (Rep.trivial k (Surface.Mod o (∅ : Set S)) k)
    0)).1 inferInstance (funext fun y => (hw y).trans (hw' y).symm)]

/-- **The link with the stable classes**: on a surface with one boundary circle, capped by a disc,
the classes become `κᵢ`. -/
theorem isKappaClass_restrict (hS : Surface.IsOfType S g 0 0) {S₁ : Type} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {f : S₁ → S}
    {cap : Surface.Mod o₁ (∅ : Set S₁) →* Surface.Mod o ({x} : Set S)}
    (hf : IsGluingOn o₁ o f 0 1) (hx : x ∉ range f) (hcap : IsPointedExtensionHom o₁ o x cap f)
    {i : ℕ} {κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)}
    (h : IsMMMClass ℚ o i κ) :
    IsKappaClass o₁ g i (groupCohomology.map (A := Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ)
      (B := Rep.trivial ℚ (Surface.Mod o₁ (∅ : Set S₁)) ℚ) ((forgetMarked o {x}).comp cap) (𝟙 _)
      (2 * i) κ) := by
  have hg : 2 ≤ g := by
    obtain ⟨g', -, -, -, hg, hS', -⟩ := h
    exact hS'.genus_unique hS ▸ hg
  have := hS.t2Space
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h₁ := hf.isOfType_of_disc hS
  -- the class as an integral at the marked point of the capping
  obtain ⟨e, he, -⟩ := existsUnique_isEulerClass ℚ hS (by omega) o x
  obtain ⟨κ₀, ⟨T, hv, hT⟩, -⟩ := he.existsUnique_integral hS hg (cupPow e i)
  obtain rfl := (existsUnique_isMMMClass ℚ hS hg o i).unique h ⟨g, x, e, T, hg, hS, he, hv, hT⟩
  -- the universal bundle of the capped surface is the pull-back
  obtain ⟨κ', hκ', -⟩ := KappaSanity.existsUnique_isKappaClass_capping h₁ hg ⟨o, hS⟩ hf hx hcap
    ((isVerticalEulerClass_iff hS hf hx hcap).2 ⟨e, he, rfl⟩) i
  obtain ⟨ρ, -⟩ := he.exists_fibre hS hg
  obtain ⟨-, -, -, -, ev', hev', r, ⟨-, rfl⟩, T', hv', -, -, hT'⟩ := id hκ'
  obtain ⟨e', he', rfl⟩ := (isVerticalEulerClass_iff hS hf hx hcap).1 hev'
  obtain rfl := (existsUnique_isEulerClass ℚ hS (by omega) o x).unique he he'
  have hsq : (forgetMarked o ({x} : Set S)).comp (bundlePoint o₁ o x cap) =
      ((forgetMarked o {x}).comp cap).comp (bundleProj o₁ o x cap) :=
    MonoidHom.ext fun y => (show _ = _ from y.2).symm
  have hκ : IsKappaIntegral (forgetMarked o ({x} : Set S)) e g i κ := ⟨T, hv, hT.2.2⟩
  rw [← hκ.eq_map (forgetMarked_singleton_surjective o x) hg ρ hsq ⟨T', hv', hT'⟩]
  exact ⟨S, _, _, _, ⟨o, hS⟩, x, cap, f, hf, hx, hcap, hκ'⟩

/-- **An example**: the standard surface of genus two has exactly one class in each degree, and the
class of degree zero is not zero. -/
theorem exists_mmmClass_standard :
    ∃ Sg : Surface.ClosedOriented (Surface.standard 2) 2,
      (∀ i, ∃! κ, IsMMMClass ℤ Sg.orientation i κ) ∧ ¬ IsMMMClass ℤ Sg.orientation 0 0 := by
  let Sg := Surface.Hyperelliptic.standardClosedOriented 2
  refine ⟨Sg, existsUnique_isMMMClass ℤ Sg.isOfType le_rfl Sg.orientation, fun h => ?_⟩
  obtain ⟨w, hw, hv⟩ := (mmmClass_zero_iff Sg.isOfType le_rfl).1 h
  have h0 := iCocycles_zero_eq_of_π_eq (hw.trans (map_zero _).symm) ![]
  rw [hv, map_zero, Pi.zero_apply] at h0
  norm_num at h0

/-- Surfaces that are not compact, and the sphere and the torus, have no such class. -/
theorem not_isMMMClass [IsDomain k] [CharZero k] (hS : ∀ g, 2 ≤ g → ¬ Surface.IsOfType S g 0 0)
    {i : ℕ} (κ : groupCohomology (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) (2 * i)) :
    ¬ IsMMMClass k o i κ := by
  rintro ⟨g, -, -, -, hg, h, -⟩
  exact hS g hg h

/-- The torus has none. -/
theorem not_isMMMClass_flatTorus {o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2)} {i : ℕ}
    (κ : groupCohomology (Rep.trivial ℤ (Surface.Mod o (∅ : Set (Manifold.FlatTorus 2))) ℤ)
      (2 * i)) : ¬ IsMMMClass ℤ o i κ :=
  not_isMMMClass (fun g hg h => by
    have := h.genus_unique
      (Surface.isOfType_torus.of_homeomorph Surface.FlatTorusExample.toCircles.symm)
    omega) κ

/-- The plane has none. -/
theorem not_isMMMClass_plane {o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))} {i : ℕ}
    (κ : groupCohomology
      (Rep.trivial ℤ (Surface.Mod o (∅ : Set (EuclideanSpace ℝ (Fin 2)))) ℤ) (2 * i)) :
    ¬ IsMMMClass ℤ o i κ :=
  not_isMMMClass (fun _ _ h => not_compactSpace_iff.2 inferInstance h.compactSpace) κ

end Classes

section Coefficients

/-- **The Euler class with other coefficients** is the image of the integral one. -/
theorem eulerClass_intCast {e : groupCohomology (Rep.trivial ℤ (Surface.Mod o ({x} : Set S)) ℤ) 2}
    (he : IsEulerClass ℤ o x e) :
    ∃ (z : cocycles (Rep.trivial ℤ (Surface.Mod o ({x} : Set S)) ℤ) 2)
      (z' : cocycles (Rep.trivial k (Surface.Mod o ({x} : Set S)) k) 2),
      π _ 2 z = e ∧ IsEulerClass k o x (π _ 2 z') ∧ ∀ y, iCocycles _ 2 z' y = iCocycles _ 2 z y :=
  he.exists_map (Int.castRingHom k)

/-- **The classes with other coefficients** are the images of the integral ones. -/
theorem mmmClass_intCast [IsDomain k] [CharZero k] {i : ℕ}
    {κ : groupCohomology (Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ) (2 * i)}
    {κ' : groupCohomology (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) (2 * i)}
    (h : IsMMMClass ℤ o i κ) (h' : IsMMMClass k o i κ') :
    ∃ (z : cocycles (Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ) (2 * i))
      (z' : cocycles (Rep.trivial k (Surface.Mod o (∅ : Set S)) k) (2 * i)),
      π _ (2 * i) z = κ ∧ π _ (2 * i) z' = κ' ∧
        ∀ y, iCocycles _ (2 * i) z' y = iCocycles _ (2 * i) z y :=
  h.exists_map (Int.castRingHom k) h'

end Coefficients

end FurtherTheorems.MMMClassSanity

end
