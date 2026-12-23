/-
A system for triangles that matches given systems of two of the pairs.
-/
import Canon.Lemmas.FloerApplications.Signs.SphereRatio.OneOfConst
import Canon.Lemmas.FloerApplications.Signs.Triangle.Blocks
import Canon.Lemmas.FloerApplications.Signs.Triangle.Twist
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Multiplicative
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Representatives

/-!
# Matching two given systems of disks

Let the third corner of a triangle of crossing families determine the other two up to joining and
let some systems of disks carry a coherent system for triangles.  Then two systems for the first
two pairs carry one as well, for some system of the third pair, once their ratios to the old ones
are one on loops with one parity on each block of the middle family: the ratios are signs of the
classes, which are extended to the third pair and to triangles, and twist the old systems.

## Main results

* `FarFloer.Signs.exists_ratio_character`: the ratio of two systems of tori is a character of the
  classes, one on constant domains.
* `FarFloer.Signs.exists_triangleOrientation_of_characters`: the matching system.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.WhitneyPath FloerAnalysis
  FloerAnalysis.Orientation FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}

omit [CompactSpace S] [ConnectedSpace S] in
/-- **The ratio character.**  Two systems of orientations for tamed paths of two crossing families
of smooth circles, any two of the paths being joined and one being the complex structure, differ
by a sign of the classes that multiplies under juxtaposition and is one on constant domains. -/
theorem exists_ratio_character [NeZero d] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hjoin : ∀ J₀ ∈ 𝒥, ∀ J₁ ∈ 𝒥,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    {Ji : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJi : Ji ∈ 𝒥)
    (hi : ∀ (s : ℝ) (q : SymmetricProductSpace S d) (v : Fin d → ℂ),
      Ji s q v = (Complex.I • v : Fin d → ℂ))
    (o o' : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))) :
    ∃ χ : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄,
        WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y →
          ℤˣ,
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y), HasSignRatio o o' φ (χ φ)) ∧
      (∀ ⦃x y z : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y)
        (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (y : SymmetricProductSpace S d) z),
        χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ') ∧
      ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) x)
        (F : S → ℤ) (k : ℤ), IsDomain (range ∘ a) (range ∘ b) φ F →
        (∀ p ∈ offCurves (range ∘ a) (range ∘ b), F p = k) → χ (x := x) (y := x) φ = 1 := by
  obtain ⟨F, hF⟩ := exists_framedTori ha hb hab has hbs
  have hfl := hasFlatCharts_tori ha hb hab has hbs
  have hT : HasTransports 𝒥 (torus (range ∘ a)) (torus (range ∘ b)) :=
    hasTransports_of_tamed hF h𝒥
  have hratio : ∀ {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) y), ∃ ε, HasSignRatio o o' φ ε := fun φ =>
    exists_hasSignRatio hfl hT (fun _ hJ => (h𝒥 _ hJ).1) hjoin o o' φ
  choose χ hχ using fun (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y) =>
      hratio φ
  have huniq : ∀ {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) y) (ε : ℤˣ),
      HasSignRatio o o' φ ε → χ x y φ = ε := fun {x y} φ ε hε => by
    obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static hfl hF x.2 y.2 φ 0
    obtain ⟨β, hβ⟩ := (h𝒥 Ji hJi).exists_framing hF hr
    exact (hχ x y φ Ji r hJi hr).unique (hε Ji r hJi hr) hJi hr hβ
  refine ⟨fun x y φ => χ x y φ, hχ, fun x y z φ φ' => huniq _ _ (hasSignRatio_juxtapose hfl hF hJi
    (fun s _ => hi s) (hratio _) (hχ _ _ φ) (hχ _ _ φ')), fun x φ G k hG hk => ?_⟩
  refine huniq φ 1 ?_
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, hv, huv, hbd⟩ := DomainDetermines.exists_homotopicWith_boundary_const ha hb hab hu
    (n := k) fun w hwa hwb => by
      have h := hasWindingAt_of_isDomain hu hG (w := w) hwa hwb
      rwa [hk w (by
        simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
        exact ⟨hwa, hwb⟩)] at h
  have he : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) x) = Quot.mk _ ⟨v, hv⟩ := Quot.sound huv
  exact hasSignRatio_one_of_boundary_const F hJi hi ⟨v, hv, he.symm, hbd⟩ (hratio _)

omit [CompactSpace S] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)] in
/-- A sign of the classes that multiplies and depends only on the domain up to a constant is the
ratio to some system of orientations. -/
theorem exists_orientation_of_character (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)))
    {κ : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄,
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hmul : ∀ ⦃x y z : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (y : SymmetricProductSpace S d) z), κ (x := x) (y := z) (juxtapose φ φ') = κ φ * κ φ')
    (hdom : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (x : SymmetricProductSpace S d) y) (F F' : S → ℤ) (k : ℤ),
      IsDomain (range ∘ a) (range ∘ b) φ F → IsDomain (range ∘ a) (range ∘ b) φ' F' →
      (∀ q ∈ offCurves (range ∘ a) (range ∘ b), F' q = F q + k) → κ φ' = κ φ) :
    ∃ o' : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b)),
      ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y), HasSignRatio o o' φ (κ φ) := by
  refine ⟨twist o κ (fun x y z φ φ' ψ r r' R T hr hr' hst hst' _ hT hψ => ?_)
    (fun x y φ φ' J r r' n M p v hr hr' hs => ?_), fun _ _ _ _ _ _ _ _ _ => rfl⟩
  · rw [eq_juxtapose_of_isOver_glue x.2 y.2 z.2 hr hr' hst hst' hT hψ]
    exact hmul φ φ'
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨g, hg⟩ := exists_isDomain φ'
    obtain ⟨k, hk⟩ := exists_eq_add_const_of_isSphereSum ha hb hab hr hr' hs hf hg
    exact hdom φ φ' f g k hf hg hk

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o₀ab oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {o₀bc obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  {o₀ac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hac : Crosses a c)
  (hcorner : ∀ ⦃x x' : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
    ⦃y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
    ⦃v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))⦄,
    TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x : SymmetricProductSpace S d) y v →
    TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (x' : SymmetricProductSpace S d) y' v' →
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ c))
      (v : SymmetricProductSpace S d) v') →
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) x') ∧
    Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
      (y : SymmetricProductSpace S d) y'))

include ha hb hc hac hcorner

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)] [CompactSpace S] in
/-- **Matching by characters, for all paths.**  Systems whose ratios to the base systems are one
on loops with one parity on each block of the middle family carry, with one system of the third
pair, a system for triangles wherever the base systems do. -/
theorem exists_system_forall_of_characters
    {χab : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄,
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y → ℤˣ}
    {χbc : ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄,
      WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hrab : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y),
      HasSignRatio o₀ab oab φ (χab φ))
    (hrbc : ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y),
      HasSignRatio o₀bc obc φ (χbc φ))
    (hmab : ∀ ⦃x y z : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (y : SymmetricProductSpace S d) z),
      χab (x := x) (y := z) (juxtapose φ φ') = χab φ * χab φ')
    (hmbc : ∀ ⦃x y z : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) z),
      χbc (x := x) (y := z) (juxtapose φ φ') = χbc φ * χbc φ')
    (hbab : ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) x)
      (F : S → ℤ), IsDomain (range ∘ a) (range ∘ b) φ F →
      HasBlockParity (range ∘ a) (range ∘ b) (⋃ i, range (b i))ᶜ F →
        χab (x := x) (y := x) φ = 1)
    (hbbc : ∀ (y : ↥(torus (range ∘ b) ∩ torus (range ∘ c)))
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (y : SymmetricProductSpace S d) y)
      (F : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ F →
      HasBlockParity (range ∘ b) (range ∘ c) (⋃ i, range (b i))ᶜ F →
        χbc (x := y) (y := y) φ = 1) :
    ∃ oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)),
      ∀ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        TriangleOrientation o₀ab o₀bc o₀ac Jab Jbc Jac 𝒦 G →
          Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) := by
  obtain ⟨χac, ε, hmac, hdom, h₁, h₂, h₃⟩ := exists_triangle_characters (χab := χab) (χbc := χbc)
    hmab hmbc (fun x y φ φ' F F' k hF hF' h => by
      obtain ⟨h₁, h₂⟩ := hasBlockParity_of_congruent ha hb hc (finite_curves_inter ha hc hac)
        (fun p hp => hF.eventually_eq ha hb hp) (fun p hp => hF'.eventually_eq hb hc hp) h
      rw [hbab x φ F hF h₁, hbbc y φ' F' hF' h₂]) hcorner
  obtain ⟨oac, hrac⟩ := exists_orientation_of_character ha hc hac o₀ac hmac hdom
  exact ⟨oac, fun _ _ _ _ _ o => ⟨twistTriangle o ε hrab hrbc hrac h₁ h₂ h₃⟩⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)] [CompactSpace S] in
/-- **Matching by characters.**  Systems whose ratios to the base systems are one on loops with one
parity on each block of the middle family carry a system for triangles. -/
theorem exists_triangleOrientation_of_characters
    {χab : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄,
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y → ℤˣ}
    {χbc : ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄,
      WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hrab : ∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y),
      HasSignRatio o₀ab oab φ (χab φ))
    (hrbc : ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y),
      HasSignRatio o₀bc obc φ (χbc φ))
    (hmab : ∀ ⦃x y z : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
        (y : SymmetricProductSpace S d) z),
      χab (x := x) (y := z) (juxtapose φ φ') = χab φ * χab φ')
    (hmbc : ∀ ⦃x y z : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) z),
      χbc (x := x) (y := z) (juxtapose φ φ') = χbc φ * χbc φ')
    (hbab : ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) x)
      (F : S → ℤ), IsDomain (range ∘ a) (range ∘ b) φ F →
      HasBlockParity (range ∘ a) (range ∘ b) (⋃ i, range (b i))ᶜ F →
        χab (x := x) (y := x) φ = 1)
    (hbbc : ∀ (y : ↥(torus (range ∘ b) ∩ torus (range ∘ c)))
      (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) (y : SymmetricProductSpace S d) y)
      (F : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ F →
      HasBlockParity (range ∘ b) (range ∘ c) (⋃ i, range (b i))ᶜ F →
        χbc (x := y) (y := y) φ = 1)
    (o : TriangleOrientation o₀ab o₀bc o₀ac Jab Jbc Jac 𝒦 G) :
    ∃ oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c)),
      Nonempty (TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) := by
  obtain ⟨oac, h⟩ := exists_system_forall_of_characters ha hb hc hac hcorner hrab hrbc hmab hmbc
    hbab hbbc
  exact ⟨oac, h _ _ _ _ _ o⟩

end FarFloer.Signs
