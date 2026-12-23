/-
Systems for triangles on a triple whose third family lies in the span of the middle one.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corners
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.MatchingClosed

/-!
# Systems for the triples of moves

In the triples of translates and slides the curves of the third family are combinations of the
middle ones and the generators of these two families are joined.  So a system for triangles whose
systems of disks orient all tamed paths gives, for any systems of the first two pairs on some of
the paths, one with the same signs of disks in all classes with equal multiplicities at points that
meet every block of the middle family.

## Main definitions and results

* `FarFloer.Signs.restrictTriangle`: a system for triangles read on fewer paths.
* `FarFloer.Signs.exists_triangleSystem`: the system.
* `FarFloer.Signs.signedCount_congr`: equal signs of disks give equal counts.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation Manifold3
  FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

section Restrict

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac 𝒥ab' 𝒥bc' 𝒥ac' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Ta Tb Tc : Set X}
  {oab : CoherentOrientation 𝒥ab' Ta Tb} {obc : CoherentOrientation 𝒥bc' Tb Tc}
  {oac : CoherentOrientation 𝒥ac' Ta Tc}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Ta ∩ Tb)}

/-- A system for triangles, with the systems of disks read on fewer paths. -/
def restrictTriangle (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (hab : 𝒥ab ⊆ 𝒥ab')
    (hbc : 𝒥bc ⊆ 𝒥bc') (hac : 𝒥ac ⊆ 𝒥ac') :
    TriangleOrientation (restrictPaths oab hab) (restrictPaths obc hbc) (restrictPaths oac hac)
      Jab Jbc Jac 𝒦 G where
  sign := o.sign
  isCoherent :=
    { o.isCoherent with
      glue_incoming := fun _ _ _ _ φ ψ K r' r b' b R hs hJ =>
        o.isCoherent.glue_incoming φ ψ K r' r b' b R hs (hab hJ)
      glue_outgoing := fun _ _ _ _ ψ φ K r r' b b' R hs hJ =>
        o.isCoherent.glue_outgoing ψ φ K r r' b b' R hs (hac hJ)
      exists_degree :=
        let ⟨g, hg, h⟩ := o.isCoherent.exists_degree
        ⟨g, hg, fun _ _ _ _ ψ φ K r r' b b' R hs hJ => h ψ φ K r r' b b' R hs (hbc hJ)⟩ }
  glue_corner _ _ _ _ ψ φ K r r' b b' R hx hs hJ :=
    o.glue_corner ψ φ K r r' b b' R hx hs (hbc hJ)

/-- Systems with equal signs of disks in the selected classes have equal signed counts. -/
theorem signedCount_congr {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {o o' : CoherentOrientation 𝒥 Ta Tb} (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Ta ∩ Tb)} {P : WhitneyClass Ta Tb (x : X) y → Prop}
    (h : ∀ φ, P φ → HasSignRatio o o' φ 1) : o'.signedCount J x y P = o.signedCount J x y P := by
  classical
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · refine finsum_congr fun O => ?_
    simp [diskSign_eq_mul_of_hasSignRatio (h φ hφ) J O]
  · rfl

end Restrict

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {d g : ℕ} [T2Space (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {a b c : Fin d → Circle → S}

/-- **A system for a triple of a move.**  Let the curves of `c` be combinations of those of `b` for
all maps to the circle, let their generators be joined and let the points `p` meet every block of
`b`.  Systems for the first two pairs then carry a system for triangles, if some systems for all
tamed paths do, after changes that keep the signs on the classes with equal multiplicities at the
points. -/
theorem exists_triangleSystem (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hspan : ∀ i, ∃ m : Fin d → ℤ, ∀ u : C(S, Circle),
      Circle.degree (u.comp ⟨c i, hc.continuous i⟩) =
        ∑ k, m k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩))
    (hjoined : ∀ y y' : ↥(torus (range ∘ b) ∩ torus (range ∘ c)),
      Nonempty (WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
        (y : SymmetricProductSpace S d) y'))
    {ι : Type*} {p : ι → S} (hp : ∀ i, p i ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c))
    (hcover : ∀ z ∈ (⋃ i, range (b i))ᶜ,
      ∃ i, p i ∈ connectedComponentIn (⋃ i, range (b i))ᶜ z)
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (h𝒥ab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (h𝒥bc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J)
    (h𝒥ac : ∀ J ∈ 𝒥ac, IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J)
    (hjoinab : ∀ J₀ ∈ 𝒥ab, ∀ J₁ ∈ 𝒥ab,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥ab) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    (hjoinbc : ∀ J₀ ∈ 𝒥bc, ∀ J₁ ∈ 𝒥bc,
      ∃ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥bc) ∧ ContinuousOn K (Icc 0 1) ∧ K 0 = J₀ ∧ K 1 = J₁)
    (hiab : complexStructurePath (SymmetricProductSpace S d) ∈ 𝒥ab)
    (hibc : complexStructurePath (SymmetricProductSpace S d) ∈ 𝒥bc)
    {Oab : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
      (torus (range ∘ a)) (torus (range ∘ b))}
    {Obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ b)) (torus (range ∘ c)) J}
      (torus (range ∘ b)) (torus (range ∘ c))}
    {Oac : CoherentOrientation {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ c)) J}
      (torus (range ∘ a)) (torus (range ∘ c))}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (O : TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G)
    (oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
    (obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))) :
    ∃ (oab' : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b)))
      (obc' : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))),
      (∀ ⦃x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))⦄
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ a) (range ∘ b) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio oab oab' φ 1) ∧
      (∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain (range ∘ b) (range ∘ c) φ F → (∀ i j, F (p i) = F (p j)) →
          HasSignRatio obc obc' φ 1) ∧
      Nonempty (TriangleOrientation oab' obc' oac Jab Jbc Jac 𝒦 G) :=
  haveI := NeZero.mk (show d ≠ 0 by rcases hd with h | ⟨h, -⟩ <;> omega)
  exists_triangleOrientation_of_blocks ha hb hc hac (joined_corners hS hd hb hc hspan hjoined)
    hab hbc has hbs hcs h𝒥ab h𝒥bc
    hjoinab hjoinbc hiab hibc (fun _ _ _ => rfl) (fun _ _ _ => rfl) hp hcover
      (restrictTriangle O h𝒥ab h𝒥bc h𝒥ac)

end FarFloer.Signs
