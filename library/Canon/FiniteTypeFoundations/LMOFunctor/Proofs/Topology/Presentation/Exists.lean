/-
Surgery presentations of bottom-top tangles in homology cubes, after Cheptea–Habiro–Massuyeau,
A functorial LMO invariant for Lagrangian cobordisms, §3.4.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Capped
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Linking
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Straighten
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Straightened

/-!
# Existence of surgery presentations

A bottom-top tangle in a homology cube has, after a change of the margins of its tubes, a surgery
presentation with straight ends whose link has an invertible symmetric linking matrix.

## Main results

* `FiniteTypeFoundations.exists_straightPresentation_of_capped`.
* `FiniteTypeFoundations.exists_unimodular_straightPresentation`.
* `FiniteTypeFoundations.exists_straightPresentation`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- A bottom-top tangle whose capped exterior sits in a rational homology sphere has a straight
surgery presentation. -/
theorem exists_straightPresentation_of_capped (T : BottomTopTangle g f)
    (N : Canon.ClosedOrientedManifold 3) [ConnectedSpace N.carrier]
    {P : Set Canon.SphereThree} {a : Canon.SphereThree → N.carrier} {j : C(T.carrier, N.carrier)}
    (hP : IsOpen P) (hout : (Canon.toSphereThree '' openCube)ᶜ ⊆ P)
    (harc : ∀ (i : ArcIndex g f) (t : ℝ) (w : ℂ), t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 →
      Canon.toSphereThree (standardArc i (t, w)) ∈ P)
    (hinj : InjOn a P) (hloc : ∀ q ∈ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a q)
    (hor : ∀ x, Canon.toSphereThree x ∈ P →
      Canon.IsPositiveFrame (N.orientation.orient (a (Canon.toSphereThree x)))
        fun i => Canon.differential 𝓘(ℝ, Space) (𝓡 3) (a ∘ Canon.toSphereThree) x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1))
    (hj : IsEmbedding j) (hrange : range j = (a '' (Canon.toSphereThree '' standardCube)ᶜ)ᶜ)
    (hparam : ∀ q : modelSurface 0 0, j (T.param q) = a (Canon.toSphereThree q))
    (htube : ∀ (i : ArcIndex g f) (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 →
      j (T.tube i p) = a (Canon.toSphereThree (standardArc i ((p.1 : ℝ), (p.2 : ℂ)))))
    (hhom : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) :
    ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
      (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ),
        IsStraightPresentation S T' (fun _ => 1) ∧ IsCircleLinkingMatrix S Lk ∧ Lk.IsSymm ∧
          Lk.det.natAbs = Manifold3.firstHomologyOrder N.carrier := by
  obtain ⟨L, τ, ψ, σ, D, V, W, e, hL, hτ, hV, hVP, -, hVarc, he, heinj, ⟨hW, hWout, hWV, heid⟩,
      heL, heD⟩ :=
    exists_straightGluing (g := g) (f := f) N hP hout harc hinj hloc hor
  obtain ⟨T', hcob, hpres, τ', σ', S, hL', hS, hcirc, hframe⟩ :=
    exists_presentation_of_straightened T N hinj hloc hj hrange hparam htube hL hτ hV hVP hW hWout
      hWV hVarc he heinj heid heL heD
  obtain ⟨Lk, hLk, hsymm, -, hdet⟩ := exists_circleLinkingMatrix N hhom hL' S _ hcirc hframe
  exact ⟨T', hcob, hpres, L.numComponents, S, Lk, hS, hLk, hsymm, hdet⟩

/-- A bottom-top tangle in a homology cube becomes, by a change of the margins of its tubes which
keeps what it presents, one with a straight presentation of speed `1` whose linking matrix is
symmetric and invertible over the integers. -/
theorem exists_unimodular_straightPresentation (T : BottomTopTangle g f)
    (hT : T.toCobordism.IsHomologyCube) :
    ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
      (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ),
        IsStraightPresentation S T' (fun _ => 1) ∧ IsCircleLinkingMatrix S Lk ∧ Lk.IsSymm ∧
          IsUnit Lk.det := by
  obtain ⟨N, _, P, a, j, hP, hout, harc, hinj, hloc, hor, hj, hrange, hparam, htube, hhom⟩ :=
    exists_cappedExterior T
  obtain ⟨T', hc, hPr, k, S, Lk, hS, hLk, hsymm, hdet⟩ := exists_straightPresentation_of_capped T N
    hP hout harc hinj hloc hor hj hrange hparam htube (hhom hT).1
  exact ⟨T', hc, hPr, k, S, Lk, hS, hLk, hsymm,
    Int.isUnit_iff_natAbs_eq.2 (hdet.trans (hhom hT).2)⟩

/-- **Straight presentations exist.** A bottom-top tangle in a homology cube becomes, by a change
of the margins of its tubes which keeps what it presents, one with a straight presentation of
speed `1` whose linking matrix is symmetric and invertible over the rationals. -/
theorem exists_straightPresentation (T : BottomTopTangle g f)
    (hT : T.toCobordism.IsHomologyCube) :
    ∃ T' : BottomTopTangle g f, T'.toCobordism = T.toCobordism ∧
      (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (Lk : Matrix (Fin k) (Fin k) ℤ),
        IsStraightPresentation S T' (fun _ => 1) ∧ IsCircleLinkingMatrix S Lk ∧ Lk.IsSymm ∧
          Lk.det ≠ 0 := by
  obtain ⟨T', hc, hP, k, S, Lk, hS, hLk, hsymm, hdet⟩ :=
    exists_unimodular_straightPresentation T hT
  exact ⟨T', hc, hP, k, S, Lk, hS, hLk, hsymm, hdet.ne_zero⟩

end FiniteTypeFoundations

end
