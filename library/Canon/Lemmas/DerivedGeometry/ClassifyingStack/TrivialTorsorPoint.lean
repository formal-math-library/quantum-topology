import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# The point of the trivial torsor is the tautological point

A prestack under the classifying prestack of an affine group scheme `G` has a point given by the
trivial torsor.  Over a `ℚ`-algebra this point is unique up to natural equivalence, and it is the
one whose value at each ordinary algebra is the trivial torsor there: it is the tautological map
`pt ⟶ pt/G`.

## Main results

* `DerivedGeometry.isTrivialTorsorPoint_iff_forall_edge`: its values are the trivial torsors.
* `DerivedGeometry.exists_isTrivialTorsorPoint_iff`: the point exists and is unique.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Z : Prestack k}

/-- The trivial torsor lies over the ground ring. -/
private theorem proj_trivialTorsor (η : classifyingPoints k H ⟶ Z.obj) :
    Z.proj.app _ (η.left.app _ (trivialTorsor k H)) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The trivial torsor lies over an initial object. -/
private theorem isStronglyInitial_proj_trivialTorsor (η : classifyingPoints k H ⟶ Z.obj) :
    InfinityCat.IsStronglyInitial (Z.proj.app _ (η.left.app _ (trivialTorsor k H))) :=
  (congrArg InfinityCat.IsStronglyInitial (proj_trivialTorsor η)).mpr
    (isStronglyInitial_ofAlgebraFunctor_ground k)

/-- **The values of the trivial torsor.**  Over a `ℚ`-algebra `k` a point `π` of a prestack under
the classifying prestack is the trivial torsor if and only if its value at each ordinary algebra `R`
is joined, over the identity of `R`, to the trivial torsor over `R`. -/
theorem isTrivialTorsorPoint_iff_forall_edge [Algebra ℚ k] {η : classifyingPoints k H ⟶ Z.obj}
    {π : Prestack.point k ⟶ Z} :
    IsTrivialTorsorPoint k H η π ↔ ∀ x : (classifyingPoints k H).left _⦋0⦌,
      ∃ e : SSet.Edge (η.left.app _ x)
          ((Prestack.Hom.points π).app _ ((classifyingPoints k H).hom.app _ x)),
        Z.proj.app _ e.edge =
          (animatedAlgebras k : SSet.{u + 1}).σ 0 (Z.proj.app _ (η.left.app _ x)) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  constructor
  · rintro ⟨e⟩ x
    obtain ⟨a⟩ := (isStronglyInitial_toAnimated_ground k).nonempty_edge
      ((classifyingPoints k H).hom.app _ x)
    obtain ⟨b⟩ : Nonempty (SSet.Edge (trivialTorsor k H) x) := by
      obtain ⟨y, rfl⟩ : ∃ y, x = ComposableArrows.mk₀ y := ⟨_, ComposableArrows.ext₀ rfl⟩
      exact ⟨nerve.homEquiv.symm ⟨CommAlgCat.ofHom (Algebra.ofId k y.base), 1, rfl⟩⟩
    have hx := isStronglyInitial_proj_trivialTorsor η
    have hw : Z.proj.app _ (η.left.app _ x) = Z.proj.app _
        ((Prestack.Hom.points π).app _ ((classifyingPoints k H).hom.app _ x)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) x).trans
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app (Prestack.Hom.points_proj π) (op ⦋0⦌)) _).symm
    obtain ⟨j, hj, -⟩ := InfinityCat.exists_edge_over Z.property hw (SSet.edgeClass (b.map η.left))
      (SSet.edgeClass e ≫ SSet.edgeClass (a.map (Prestack.Hom.points π))) (hx.hom_eq _ _)
    exact ⟨j, hj⟩
  · intro h
    obtain ⟨e, -⟩ := h (trivialTorsor k H)
    obtain ⟨a⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
    have hk : (classifyingPoints k H).hom.app _ (trivialTorsor k H) =
        (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
      congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    have a' : SSet.Edge ((classifyingPoints k H).hom.app _ (trivialTorsor k H))
        ((toAnimated k).app _ (algebraVertex (groundSemifree k))) := hk ▸ a
    exact ⟨(InfinityCat.TwoCells.exists_homMk_eq (SSet.edgeClass e ≫
      SSet.edgeClass (a'.map (Prestack.Hom.points π)))).choose⟩

/-- **There is exactly one point of the trivial torsor.**  A prestack under the classifying prestack
over a `ℚ`-algebra has a point `π₀` such that the points that are the trivial torsor are those
naturally equivalent to `π₀`. -/
theorem exists_isTrivialTorsorPoint_iff [Algebra ℚ k] (η : classifyingPoints k H ⟶ Z.obj) :
    ∃ π₀ : Prestack.point k ⟶ Z, ∀ π : Prestack.point k ⟶ Z, IsTrivialTorsorPoint k H η π ↔
      InfinityCat.AreNaturallyEquivalentOver Z.proj π₀.hom.left π.hom.left := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have := SSet.quasicategory_of_innerFibration Z.proj
  have hx := isStronglyInitial_proj_trivialTorsor η
  obtain ⟨σ, hσ, hσa⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Z.property (𝟙 _)
    (isStronglyInitial_ofAlgebraFunctor_ground k) (η.left.app _ (trivialTorsor k H))
    (proj_trivialTorsor η)
  obtain ⟨a⟩ := animatedAlgebras.nonempty_edge_ground (k := k)
  let π₀ : Prestack.point k ⟶ Z := ObjectProperty.homMk (Over.homMk σ hσ)
  have e : SSet.Edge (η.left.app _ (trivialTorsor k H)) ((Prestack.Hom.points π₀).app _
      ((toAnimated k).app _ (algebraVertex (groundSemifree k)))) := hσa ▸ a.map σ
  refine ⟨π₀, fun π => ⟨fun ⟨e'⟩ => ?_, fun h => ?_⟩⟩
  · have hw (ρ : Prestack.point k ⟶ Z) : ρ.hom.left ≫ Z.proj = 𝟙 _ := Over.w ρ.hom
    have hππ' := (hw π₀).trans (hw π).symm
    obtain ⟨j, hj, -⟩ := InfinityCat.exists_edge_over Z.property
      (ConcreteCategory.congr_hom (NatTrans.congr_app hππ' (op ⦋0⦌)) _) (SSet.edgeClass e)
      (SSet.edgeClass e') (hx.hom_eq _ _)
    have hv := (isStronglyInitial_toAnimated_ground k).leftAnodyne
    rw [SSet.yonedaEquiv_symm_zero] at hv
    exact SSet.leftFibrations.areNaturallyEquivalentOver_of_vertex Z.property _ hv hππ'
      (SSet.leftFibrations.areNaturallyEquivalentOver_of_edges Z.property (SSet.Edge.id _) j
        ((SSet.σ_naturality_apply _ _ _).trans hj.symm))
  · obtain ⟨i⟩ := InfinityCat.nonempty_hoObj_iso_of_areNaturallyEquivalent
      h.areNaturallyEquivalent ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
    exact ⟨(InfinityCat.TwoCells.exists_homMk_eq (SSet.edgeClass e ≫ i.hom)).choose⟩

end DerivedGeometry
