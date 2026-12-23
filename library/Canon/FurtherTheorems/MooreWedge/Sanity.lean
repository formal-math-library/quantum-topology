/-
Tests for wedges of Moore spectra.
-/
import Canon.Lemmas.FurtherTheorems.MooreWedge.Square
import Canon.Lemmas.FurtherProofs.ReflectionComparison.PlanePoint
import Canon.Lemmas.FurtherProofs.ReflectionComparison.PlaneSquare
import Canon.Lemmas.Topology.FormalSuspensionContraction
import Canon.FurtherTheorems.MooreWedge
import Canon.Topology.MooreSpace.Sanity

/-!
# Tests for wedges of Moore spectra

* Being a wedge of Moore spectra is a property of the stable homotopy type, and the wedges are those
  of the library, `PointedTopCat.iWedge`: `isWedgeOfMooreSpectra_congr`, `isWedgeOfMooreSpectra_iff`.
* The formal suspensions of a Moore space are wedges of Moore spectra, among them those of spheres,
  of contractible spaces and of the real projective plane, and so are the wedges of spheres of
  different dimensions.
* Homology alone decides: the formal suspensions of a CW complex whose reduced homology lies in one
  degree are Moore spectra, whatever its fundamental group is.
* Formal suspensions and reduced suspensions of such spectra are such spectra.
* No formal suspension of the complex projective plane is a wedge of Moore spectra: `Sq²` is not zero
  on it.
-/

namespace FurtherTheorems.MooreWedge.Sanity

open AlgebraicTopology CategoryTheory Kirby Limits Topology FurtherProofs.ReflectionComparison

variable {V W : FormalSuspension.{0}}

/-! ### Wedges -/

/-- Isomorphic pointed spaces have stably homotopy equivalent formal suspensions. -/
theorem stablyEquivalent_of_iso {X Y : PointedTopCat.{0}} (e : X ≅ Y) (d : ℤ) :
    (⟨X, d⟩ : FormalSuspension.{0}).StablyEquivalent (⟨Y, d⟩ : FormalSuspension.{0}) := by
  have hcont : ∀ {Z : PointedTopCat.{0}} (g : Z ⟶ Z), g = 𝟙 Z →
      ContinuousMap.BasedHomotopic g.right.hom (ContinuousMap.id _) Z.pt Z.pt := by
    rintro Z _ rfl
    exact ContinuousMap.homotopicOfPairs_of_map ⟨fun p => p.2, continuous_snd⟩
      (fun _ => rfl) (fun _ => rfl) fun _ _ hx => hx
  exact FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    ⟨⟨⟨e.hom.right.hom, PointedTopCat.hom_pt _⟩, ⟨e.inv.right.hom, PointedTopCat.hom_pt _⟩,
      hcont _ e.hom_inv_id, hcont _ e.inv_hom_id⟩⟩

/-- Being a wedge of Moore spectra is a property of the stable homotopy type. -/
theorem isWedgeOfMooreSpectra_congr (h : V.StablyEquivalent W) :
    IsWedgeOfMooreSpectra V ↔ IsWedgeOfMooreSpectra W :=
  ⟨fun ⟨J, M, n, d, hM, hV⟩ => ⟨J, M, n, d, hM, h.symm.trans hV⟩,
    fun ⟨J, M, n, d, hM, hW⟩ => ⟨J, M, n, d, hM, h.trans hW⟩⟩

/-- The wedge is that of the library: `W` is a wedge of Moore spectra exactly when it is stably
homotopy equivalent to a formal suspension of the wedge of iterated reduced suspensions of Moore
spaces. -/
theorem isWedgeOfMooreSpectra_iff :
    IsWedgeOfMooreSpectra W ↔ ∃ (J : Type) (M : J → PointedTopCat.{0}) (n : J → ℕ) (d : ℤ),
      (∀ j, ∃ (G : Type) (_ : AddCommGroup G) (m : ℕ), IsMooreSpace G m (M j).right) ∧
        W.StablyEquivalent ⟨PointedTopCat.iWedge fun j =>
          (PointedTopCat.iteratedSuspension (n j)).obj (M j), d⟩ := by
  have key : ∀ {J : Type} (X : J → PointedTopCat.{0}) (d : ℤ),
      (⟨∐ X, d⟩ : FormalSuspension.{0}).StablyEquivalent
        (⟨PointedTopCat.iWedge X, d⟩ : FormalSuspension.{0}) := fun X d =>
    stablyEquivalent_of_iso
      ((coproductIsCoproduct X).coconePointUniqueUpToIso (PointedTopCat.iWedgeIsColimit X)) d
  exact ⟨fun ⟨J, M, n, d, hM, hW⟩ => ⟨J, M, n, d, hM, hW.trans (key _ d)⟩,
    fun ⟨J, M, n, d, hM, hW⟩ => ⟨J, M, n, d, hM, hW.trans (key _ d).symm⟩⟩

/-- The formal suspensions of a wedge of iterated reduced suspensions of Moore spaces are wedges of
Moore spectra. -/
theorem isWedgeOfMooreSpectra_iWedge {J : Type} {M : J → PointedTopCat.{0}}
    (hM : ∀ j, ∃ (G : Type) (_ : AddCommGroup G) (m : ℕ), IsMooreSpace G m (M j).right)
    (n : J → ℕ) (d : ℤ) : IsWedgeOfMooreSpectra
      ⟨PointedTopCat.iWedge fun j => (PointedTopCat.iteratedSuspension (n j)).obj (M j), d⟩ :=
  isWedgeOfMooreSpectra_iff.2 ⟨J, M, n, d, hM, .refl _⟩

/-- Formal suspensions of a wedge of Moore spectra are wedges of Moore spectra. -/
theorem isWedgeOfMooreSpectra_suspend (h : IsWedgeOfMooreSpectra W) (m : ℤ) :
    IsWedgeOfMooreSpectra (W.suspend m) :=
  let ⟨J, M, n, d, hM, hW⟩ := h
  ⟨J, M, n, d + m, hM, hW.suspend m⟩

/-- Reduced suspensions of a wedge of Moore spectra are wedges of Moore spectra. -/
theorem isWedgeOfMooreSpectra_suspension (h : IsWedgeOfMooreSpectra W) :
    IsWedgeOfMooreSpectra ⟨PointedTopCat.suspension.obj W.space, W.degree⟩ :=
  (isWedgeOfMooreSpectra_congr (FormalSuspension.stablyEquivalent_suspension _ _)).2
    (isWedgeOfMooreSpectra_suspend h 1)

/-! ### Examples -/

/-- A formal suspension of a Moore space, a Moore spectrum, is a wedge of one Moore spectrum. -/
theorem isWedgeOfMooreSpectra_of_isMooreSpace {X : PointedTopCat.{0}} {G : Type} [AddCommGroup G]
    {m : ℕ} (h : IsMooreSpace G m X.right) (d : ℤ) : IsWedgeOfMooreSpectra ⟨X, d⟩ :=
  ⟨Unit, fun _ => X, fun _ => 0, d, fun _ => ⟨G, inferInstance, m, h⟩,
    stablyEquivalent_of_iso ((Cofan.IsColimit.mk (Cofan.mk X fun _ => 𝟙 X) (fun s => s.inj ())
      (fun _ _ => Category.id_comp _) fun _ f hf =>
        (Category.id_comp f).symm.trans (hf ())).coconePointUniqueUpToIso
          (coproductIsCoproduct fun _ : Unit => X)) d⟩

/-- **Homology alone.**  If the reduced homology of a CW complex lies in one degree, its formal
suspensions at a vertex are wedges of one Moore spectrum, whatever its fundamental group is. -/
theorem isWedgeOfMooreSpectra_of_subsingleton_homology {X : PointedTopCat.{0}} [CWSpace X.right]
    (hX : X.pt ∈ (RelCWComplex.skeleton (Set.univ : Set X.right) 0 : Set X.right)) {n : ℕ}
    (h : ∀ k, k ≠ n → Subsingleton (TopCat.reducedSingularHomology ℤ X.right k)) (d : ℤ) :
    IsWedgeOfMooreSpectra ⟨X, d⟩ := by
  have hX' := FormalSuspension.stablyEquivalent_iteratedSuspension X 2 (d - 2)
  rw [Nat.cast_ofNat, sub_add_cancel] at hX'
  exact (isWedgeOfMooreSpectra_congr hX').1
    (isWedgeOfMooreSpectra_of_isMooreSpace (isMooreSpace_iteratedSuspension_two hX ⟨.refl _⟩ h) _)

/-- The sphere spectra of all degrees are wedges of Moore spectra. -/
theorem isWedgeOfMooreSpectra_sphere (k : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (d : ℤ) :
    IsWedgeOfMooreSpectra ⟨PointedTopCat.of _ x, d⟩ :=
  isWedgeOfMooreSpectra_of_isMooreSpace (isMooreSpace_sphere k) d

/-- The formal suspensions of the real projective plane are wedges of Moore spectra. -/
theorem isWedgeOfMooreSpectra_sixVertexProjectivePlane (x : SixVertexProjectivePlane) (d : ℤ) :
    IsWedgeOfMooreSpectra ⟨PointedTopCat.of _ x, d⟩ :=
  isWedgeOfMooreSpectra_of_isMooreSpace isMooreSpace_sixVertexProjectivePlane d

/-- The trivial spectrum is a wedge of Moore spectra. -/
theorem isWedgeOfMooreSpectra_unit (d : ℤ) : IsWedgeOfMooreSpectra ⟨PointedTopCat.of Unit (), d⟩ :=
  isWedgeOfMooreSpectra_of_isMooreSpace isMooreSpace_unit_one d

/-- The formal suspensions of a space that a homotopy fixing the base point contracts to it are
wedges of Moore spectra. -/
theorem isWedgeOfMooreSpectra_of_contraction {X : PointedTopCat.{0}}
    (K : C(unitInterval × X.right, X.right)) (h0 : ∀ x, K (0, x) = x) (h1 : ∀ x, K (1, x) = X.pt)
    (hpt : ∀ u, K (u, X.pt) = X.pt) (d : ℤ) : IsWedgeOfMooreSpectra ⟨X, d⟩ :=
  (isWedgeOfMooreSpectra_congr (FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv
    (E := ⟨X, d⟩) (F := ⟨PointedTopCat.of Unit (), d⟩) rfl <|
      ContinuousMap.nonempty_basedHomotopyEquiv_of_contraction (Y := Unit) X.pt () K h0 h1 hpt)).2
    (isWedgeOfMooreSpectra_unit d)

/-- The formal suspensions of the Sierpiński space, which is contractible but not Hausdorff, are
wedges of Moore spectra. -/
theorem isWedgeOfMooreSpectra_sierpinski (d : ℤ) :
    IsWedgeOfMooreSpectra ⟨PointedTopCat.of Prop True, d⟩ :=
  let K : C(unitInterval × Prop, Prop) := ⟨fun q => q.2 ∨ 0 < q.1, continuous_Prop.2 <|
    (continuous_Prop.1 continuous_snd).union <|
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)⟩
  isWedgeOfMooreSpectra_of_contraction (X := PointedTopCat.of Prop True) K
    (fun _ => propext ⟨fun h => h.resolve_right (lt_irrefl _), Or.inl⟩)
    (fun _ => eq_true (Or.inr zero_lt_one)) (fun _ => eq_true (Or.inl trivial)) d

/-- A wedge of spheres of dimensions `n j`, as iterated suspensions of a two-point space, is a wedge
of Moore spectra. -/
theorem isWedgeOfMooreSpectra_iWedge_sphere {J : Type} (n : J → ℕ) (d : ℤ) :
    IsWedgeOfMooreSpectra ⟨PointedTopCat.iWedge fun j =>
      (PointedTopCat.iteratedSuspension (n j)).obj (PointedTopCat.of Bool false), d⟩ :=
  isWedgeOfMooreSpectra_iWedge (fun _ => ⟨ℤ, inferInstance, 0, isMooreSpace_bool⟩) n d

/-! ### The complex projective plane -/

/-- The second cohomology modulo two of the complex projective plane relative to a point is not
zero. -/
theorem exists_ne_zero_projectivePlane (p : ProjectivePlane) :
    ∃ c : relativeCohomology (ZMod 2) ProjectivePlane (ZMod 2) {p} 2, c ≠ 0 := by
  obtain ⟨v, -⟩ := FurtherTheory.ProjectivePlaneSquare.exists_lineValue.{0} (ZMod 2)
  have := v.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℤ ProjectivePlane (ZMod 2) 2)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have hpt : ∀ m, m ≠ 0 → Subsingleton (singularCohomologyB (ZMod 2) ({p} : Set ProjectivePlane)
      (ZMod 2) m) := fun m hm => subsingleton_singularCohomology_of_subsingleton (ZMod 2) _ _ hm
  have := hpt 1 one_ne_zero
  have := hpt (1 + 1) two_ne_zero
  obtain ⟨c, hc⟩ := (relativeCohomology.forget_bijective_of_subsingleton (ZMod 2) (ZMod 2)
    (S := {p}) (n := 1)).2 (Submodule.Quotient.mk
      ⟨φ.1, mem_singularCocycles_iff.2 (mem_singularCocycles_iff.1 φ.2)⟩)
  refine ⟨c, fun h => ha ?_⟩
  rw [h, map_zero] at hc
  obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hc.symm)
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨ζ, hζ⟩)

/-- **The complex projective plane is no wedge of Moore spectra**, nor are its formal suspensions. -/
theorem not_isWedgeOfMooreSpectra_projectivePlane (d : ℤ) :
    ¬ IsWedgeOfMooreSpectra ⟨PointedTopCat.of ProjectivePlane middlePoint, d⟩ := by
  rintro ⟨J, M, n, e, hM, h⟩
  obtain ⟨x, hx⟩ := exists_ne_zero_projectivePlane middlePoint
  obtain ⟨c, hc⟩ := FormalSuspension.exists_sq_ne_zero 2
    (⟨PointedTopCat.of ProjectivePlane middlePoint, d⟩ : FormalSuspension.{0}) (l := 2) rfl
    ⟨x, steenrodSq_two_projectivePlane_ne_zero middlePoint hx⟩
  have := sq_two_eq_zero_of_stablyEquivalent isWellPointed_projectivePlane hM
    (coproductIsCoproduct _) h (2 + d)
  exact hc (by simpa using congrArg (fun f => f c) this)

end FurtherTheorems.MooreWedge.Sanity
