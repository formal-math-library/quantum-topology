/-
Lemmas only: for a knot the combinatorial hat homology of a grid diagram is the one counted by
holomorphic disks.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SphereGroups
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticKnotDiagram
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroKnotComplex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.AnalyticTubes
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.GenusZeroDiagram
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.SignedSquare
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.NormalisedGradings

/-!
# The hat homology of a grid diagram of a knot

The groups `KnotFloer.hatHomology G S u d i` of a grid diagram `G` of a knot `K` count rectangles
with the signs of a sign assignment.  They are the hat knot Floer homology of `K` with integer
coefficients, counted by holomorphic disks on any diagram of `K` and with any coherent system of
orientations.  A diagram without circles has one generator, and then the knot has a diagram with
circles and one generator as well.

## Main results

* `ComparisonTheorems.HatHomology.holdsForGenericPath_exists_linearEquiv`: the groups of a diagram.
* `ComparisonTheorems.HatHomology.isHatHomology_hatHomology`: the groups of a grid diagram.
* `ComparisonTheorems.HatHomology.isHatHomology_iff`: all groups with this property.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Transport
open FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer KnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The tori of corresponding circles on two surfaces meet in as many points. -/
theorem subsingleton_torus_inter {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    {d d' : ℕ} {a b : Fin d → Circle → S} {a' b' : Fin d' → Circle → S'} (g : S ≃ S')
    (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (ha' : Pairwise fun i j => Disjoint (range (a' i)) (range (a' j)))
    (hb' : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (hl : (range fun i => range (a' i)) = range fun i => range (g ∘ a i))
    (hu : (range fun i => range (b' i)) = range fun i => range (g ∘ b i))
    [Subsingleton ↥(torus (range ∘ a) ∩ torus (range ∘ b))] :
    Subsingleton ↥(torus (range ∘ a') ∩ torus (range ∘ b')) := by
  have hi : ∀ {c : Fin d → Circle → S}, (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Injective fun i => range (g ∘ c i) := fun {c} h i j hij =>
    injective_range_of_disjoint h (g.injective.image_injective
      ((range_comp g (c i)).symm.trans (hij.trans (range_comp g (c j)))))
  obtain ⟨π, hπ⟩ := exists_equiv_of_range_eq (hi ha) (injective_range_of_disjoint ha') hl.symm
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_range_eq (hi hb) (injective_range_of_disjoint hb') hu.symm
  obtain rfl := Fin.equiv_iff_eq.1 ⟨π⟩
  have key : ∀ {c : Fin d' → Circle → S} {c' : Fin d' → Circle → S'} {κ : Fin d' ≃ Fin d'},
      (∀ i, range (c' i) = range (g ∘ c (κ i))) → ∀ x ∈ torus (range ∘ c'),
        SymmetricProductSpace.map g.symm x ∈ torus (range ∘ c) := by
    rintro c c' κ h _ ⟨p, hp, rfl⟩
    rw [SymmetricProductSpace.map_mk]
    refine ⟨fun i => g.symm (p (κ.symm i)), fun i => ?_,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨κ, ?_⟩⟩
    · obtain ⟨t, ht⟩ := (h _).le (hp (κ.symm i))
      exact ⟨t, by simp [← ht]⟩
    · exact funext fun i => by simp
  have hg : ∀ x : ↥(torus (range ∘ a') ∩ torus (range ∘ b')),
      SymmetricProductSpace.map g (SymmetricProductSpace.map g.symm x.1) = x.1 := fun x => by
    rw [SymmetricProductSpace.map_map, g.self_comp_symm]
    exact SymmetricProductSpace.map_id' x.1
  refine ⟨fun x y => Subtype.ext ?_⟩
  rw [← hg x, ← hg y]
  exact congrArg (SymmetricProductSpace.map g) (congrArg Subtype.val (Subsingleton.elim
    (⟨_, key hπ x.1 x.2.1, key hρ x.1 x.2.2⟩ : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
    ⟨_, key hπ y.1 y.2.1, key hρ y.1 y.2.2⟩))

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}

/-- A knot with a diagram without circles has one with circles and at most one generator. -/
theorem exists_isDiagramOf_subsingleton (hD : IsHatHomology.IsDiagramOf D z K) (hg : D.genus = 0) :
    ∃ (E : AnalyticDiagram (Manifold.sphereOrientation 3)) (_ : 0 < E.genus + 1 - 1)
      (y : E.Surface), IsHatHomology.IsDiagramOf E y K ∧ Subsingleton E.Generator := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  obtain ⟨P, p, hk, hP, -, hsub⟩ := exists_isKnotDiagramOf_subsingleton hD hg
  obtain ⟨E, hd, g, -, hE, -, hl, hu⟩ := exists_analyticDiagram_of_isKnotDiagramOf hk hP
  have h : Subsingleton ↥(torus (range ∘ P.lower) ∩ torus (range ∘ P.upper)) := hsub
  exact ⟨E, hd, g p, hE, subsingleton_torus_inter g.toEquiv P.lower_disjoint P.upper_disjoint
    (AnalyticBridge.pointed E hd).lower_disjoint (AnalyticBridge.pointed E hd).upper_disjoint hl hu⟩

/-- The groups of a diagram with at most one generator are free on the generators. -/
theorem nonempty_piece_linearEquiv_of_subsingleton [Subsingleton D.Generator]
    {M A : D.Generator → ℤ} (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint z M A) (or : D.Orientations)
    (J : D.StructurePath) (e i : ℤ) :
    Nonempty (IsHatHomology.piece (bothDifferential ℤ or J z) M A e i ≃ₗ[ℤ]
      ({x : D.Generator | M x = e ∧ A x = i} →₀ ℤ)) := by
  have h₀ : ∀ x, bothDifferential ℤ or J z (single x 1) = 0 := fun x => Finsupp.ext fun y => by
    by_contra hne
    have := (bothDifferential_mem_supported h (M x - 1) (A x) (single x 1) (single_mem_supported _ _
      ⟨(sub_add_cancel _ _).symm, rfl⟩) (mem_support_iff.2 hne)).1
    rw [Subsingleton.elim y x] at this
    omega
  exact nonempty_cyclesModBoundaries_equiv (fun x _ => h₀ x) fun x _ => h₀ x

/-- A knot-filtered complex has a generator. -/
theorem nonempty_generator_of_isKnotFilteredComplex {J : D.StructurePath} {M A : D.Generator → ℤ}
    {δ C F} (h : IsKnotFilteredComplex (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J K M A δ C
      F) : Nonempty D.Generator := by
  obtain ⟨c, -, -, hc, -⟩ := h.hat_homology
  by_contra hne
  have : IsEmpty ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
    torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := not_nonempty_iff.1 hne
  exact hc ⟨0, Subsingleton.elim _ _⟩

/-- The gradings of a knot-filtered complex with at most one generator are zero. -/
theorem eq_zero_of_isKnotFilteredComplex [Subsingleton D.Generator] {J : D.StructurePath}
    {M A : D.Generator → ℤ} {δ C F}
    (h : IsKnotFilteredComplex (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J K M A δ C F)
    (x : D.Generator) : M x = 0 ∧ A x = 0 := by
  have hx : ∀ y : D.Generator, y = x := fun y => Subsingleton.elim y x
  have hM : M x = 0 := by
    obtain ⟨c, hc, -, hne, -⟩ := h.hat_homology
    by_contra h0
    refine hne ⟨0, (map_zero _).trans (Finsupp.ext fun y => ?_)⟩
    rw [hx y]
    exact ((Finsupp.mem_supported' _ c).1 hc x h0).symm
  refine ⟨hM, ?_⟩
  have : Unique D.Generator := uniqueOfSubsingleton x
  have hsum : IsKnotFilteredComplex.eulerSum M A = LaurentPolynomial.T (A x) := by
    refine (finsum_unique (α := D.Generator) _).trans ?_
    rw [hx default, hM, Int.negOnePow_zero, Units.val_one, one_smul]
  have h' := h.euler.2.1
  rw [hsum, LaurentPolynomial.invert_T] at h'
  have := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) (congrArg AddMonoidAlgebra.coeff h')
  omega

/-- **The complex of a diagram without circles** of a knot with trivial Alexander polynomial. -/
theorem exists_isKnotFilteredComplex_of_genus_eq_zero (hD : IsHatHomology.IsDiagramOf D z K)
    (hg : D.genus = 0) (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement 1)
    (J : D.StructurePath) : ∃ M A δ C F,
      IsKnotFilteredComplex (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J K M A δ C F := by
  have key : ∀ {d : ℕ} (_ : d = 0) {a b : Fin d → Set D.Surface}
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace D.Surface d)),
      IsKnotFilteredComplex.IsDiagramOf a b D.basepoint z K →
        ∃ M A δ C F, IsKnotFilteredComplex a b D.basepoint z J K M A δ C F := by
    rintro _ rfl a b J h
    obtain ⟨M, A, δ, C, F, h, -⟩ := Grid.isHolomorphicHatComplex_pointComplex h hΔ J
    exact ⟨M, A, δ, C, F, h⟩
  exact key (by omega) J (isDiagramOf_of_isKnotDiagram hD)

variable {n : ℕ} {G : Grid.Diagram n}

/-- **The groups of a diagram** of a knot, with or without circles, are those of its grid diagrams.
-/
theorem holdsForGenericPath_exists_linearEquiv (hG : G.Presents K) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (hD : IsHatHomology.IsDiagramOf D z K)
    (or : D.Orientations) :
    D.HoldsForGenericPath fun J => ∃ M A δ C F,
      IsKnotFilteredComplex (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J K M A δ C F ∧
        ∀ e i : ℤ, Nonempty (hatHomology G S u e i ≃ₗ[ℤ]
          IsHatHomology.piece (bothDifferential ℤ or J z) M A e i) := by
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  swap
  · have hd : 0 < D.genus + 1 - 1 := by omega
    refine AnalyticDiagram.holdsForGenericPath_mono
      (holdsForGenericPath_isKnotFilteredComplex hd hG S u hD or) fun J hJ => ?_
    obtain ⟨M, A, δ, C, F, h, -, e⟩ := hJ
    exact ⟨M, A, δ, C, F, h, e⟩
  have := subsingleton_generator hg
  obtain ⟨E, hd, y, hE, _⟩ := exists_isDiagramOf_subsingleton hD hg
  obtain ⟨o⟩ := AnalyticDiagram.nonempty_orientations E
  obtain ⟨J₀, M₀, A₀, δ₀, C₀, F₀, h₀, -, e₀⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (holdsForGenericPath_isKnotFilteredComplex hd hG S u hE o)
  obtain ⟨x₀⟩ := nonempty_generator_of_isKnotFilteredComplex h₀
  have : Unique E.Generator := uniqueOfSubsingleton x₀
  have hx₀ := eq_zero_of_isKnotFilteredComplex h₀
  have hΔ : IsKnotFilteredComplex.eulerSum M₀ A₀ = 1 := by
    refine (finsum_unique (α := E.Generator) _).trans ?_
    simp [hx₀]
  refine ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ => ?_⟩
  obtain ⟨M, A, δ, C, F, h⟩ :=
    exists_isKnotFilteredComplex_of_genus_eq_zero hD hg (hΔ ▸ h₀.euler) J.1
  obtain ⟨x⟩ := nonempty_generator_of_isKnotFilteredComplex h
  have : Unique D.Generator := uniqueOfSubsingleton x
  have hx := eq_zero_of_isKnotFilteredComplex h
  refine ⟨M, A, δ, C, F, h, fun e i => ?_⟩
  obtain ⟨f⟩ := e₀ e i
  obtain ⟨f₀⟩ := nonempty_piece_linearEquiv_of_subsingleton h₀.relative o J₀ e i
  obtain ⟨f₁⟩ := nonempty_piece_linearEquiv_of_subsingleton h.relative or J.1 e i
  let g : {x : E.Generator | M₀ x = e ∧ A₀ x = i} ≃ {x : D.Generator | M x = e ∧ A x = i} :=
    (Equiv.ofUnique _ _).subtypeEquiv fun x => by
      simp [hx₀, hx]
  exact ⟨f.trans (f₀.trans ((Finsupp.domLCongr g).trans f₁.symm))⟩

/-- A bigraded module that is isomorphic in every bidegree to the hat knot Floer homology of a knot
is the hat knot Floer homology of this knot. -/
theorem isHatHomology_of_linearEquiv {R : Type} [CommRing R] {H H' : ℤ → ℤ → ModuleCat.{0} R}
    (h : IsHatHomology R K H) (e : ∀ m s, Nonempty (H' m s ≃ₗ[R] H m s)) :
    IsHatHomology R K H' := by
  refine ⟨h.1, fun D z hD or => ?_⟩
  obtain ⟨U, hU, hU₀, G, hG, hGd, h⟩ := h.2 D z hD or
  exact ⟨U, hU, hU₀, G, hG, hGd, fun J hJ => ⟨(h J hJ).1, fun M A δ C F hC m s =>
    (e m s).elim fun f => ((h J hJ).2 M A δ C F hC m s).map f.trans⟩⟩

/-- **The groups of a grid diagram of a knot** are the hat knot Floer homology of the knot with
integer coefficients. -/
theorem isHatHomology_hatHomology (hG : G.Presents K) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) :
    IsHatHomology ℤ K fun d i => hatHomology G S u d i := by
  obtain ⟨D, z, -, hD⟩ := Surgery.exists_analyticKnotDiagram K
  refine ⟨⟨D, z, hD⟩, fun D z hD or => AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPath_exists_linearEquiv hG S u hD or) fun J ⟨M, A, δ, C, F, h, e⟩ =>
      ⟨⟨M, A, δ, C, F, h⟩, fun M' A' δ' C' F' h' => ?_⟩⟩
  obtain ⟨rfl, rfl⟩ := FurtherNotions.SignedKnotFloer.eq_of_isKnotFilteredComplex h h'
  exact e

/-- **Hat knot Floer homology from grid diagrams.**  The bigraded abelian groups that are the hat
knot Floer homology of a knot are exactly those that are isomorphic in every bidegree to the groups
of a grid diagram of the knot. -/
theorem isHatHomology_iff (hG : G.Presents K) (S : Grid.SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (H : ℤ → ℤ → ModuleCat ℤ) :
    IsHatHomology ℤ K H ↔ ∀ d i : ℤ, Nonempty (H d i ≃ₗ[ℤ] hatHomology G S u d i) := by
  have h' := isHatHomology_hatHomology hG S u
  refine ⟨fun h d i => ?_, isHatHomology_of_linearEquiv h'⟩
  obtain ⟨D, z, hD⟩ := h.1
  obtain ⟨or⟩ := AnalyticDiagram.nonempty_orientations D
  obtain ⟨J, ⟨⟨M, A, δ, C, F, hC⟩, hJ⟩, -, hJ'⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (h.2 D z hD or) (h'.2 D z hD or))
  exact ⟨(hJ M A δ C F hC d i).some.trans (hJ' M A δ C F hC d i).some.symm⟩

end ComparisonTheorems.HatHomology

end
