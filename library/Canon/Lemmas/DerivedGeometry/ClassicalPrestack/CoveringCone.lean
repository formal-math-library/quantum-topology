import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleConerve
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.NerveFibrationTriangle
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification

/-!
# The cone of an étale covering

An étale covering of an algebra gives a cone in the nerve of algebras, its Čech conerve, along
which the left fibrations with étale descent are local.  A set of points closed under targets of
edges that a point reaches over the covering contains every point of a lift of the conerve below
that point.

## Main results

* `DerivedGeometry.exists_coveringCone`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

/-- The morphism of an edge that is a given arrow. -/
theorem exists_homEquiv_eq_of_edge_eq {C : Type*} [Category C] {a c : (nerve C) _⦋0⦌}
    (e : SSet.Edge a c) {A B : C} (φ : A ⟶ B) (he : e.edge = ComposableArrows.mk₁ φ) :
    ∃ (ha : nerveEquiv a = A) (hc : nerveEquiv c = B),
      nerve.homEquiv e = eqToHom ha ≫ φ ≫ eqToHom hc.symm := by
  obtain ⟨x, hx, hy⟩ := e
  subst he hx hy
  refine ⟨rfl, rfl, (nerve.homEquiv_apply _).trans ?_⟩
  simp
  rfl

variable {k : Type u} [CommRing k]

/-- **The cone of an étale covering.** -/
theorem exists_coveringCone {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (hf : f.hom.toRingHom.Etale) (hff : f.hom.toRingHom.FaithfullyFlat) :
    ∃ (K K' : Over (nerve (CommAlgCat.{u} k))) (g : K ⟶ K') (_ : Mono g.left)
      (t : K'.left _⦋0⦌),
      (∀ W : Over (nerve (CommAlgCat.{u} k)), leftFibrations W.hom →
        HasClassicalEtaleDescent W → Restricts g W) ∧
      leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧
      K'.hom.app _ t = nerveEquiv.symm R ∧
      ∀ (V : Over (nerve (CommAlgCat.{u} k))), leftFibrations V.hom → ∀ (b : K' ⟶ V)
        (Z : Set (V.left _⦋0⦌)), (∀ a c : V.left _⦋0⦌, Edge a c → a ∈ Z → c ∈ Z) →
        (∃ e : V.left _⦋1⦌, V.left.δ 1 e = b.left.app _ t ∧
          V.hom.app _ e = ComposableArrows.mk₁ f ∧ V.left.δ 0 e ∈ Z) →
        ∀ j, (g.left ≫ b.left).app _ j ∈ Z := by
  let s : AsSmall.{u + 1} (Under R) := AsSmall.up.obj (Under.mk f)
  let y : AsSmall.{u + 1} (Under R) := AsSmall.up.obj (Under.mk (𝟙 R))
  let F := translateAlgebras s y
  have hF : IsEtaleConerve F := isEtaleConerve_translates s y hf hff
  let g : Over.mk (nerveMap smallAugmentation.{u + 1} ≫ conerveDiagram F) ⟶
      Over.mk (conerveDiagram F) := Over.homMk (nerveMap smallAugmentation.{u + 1}) rfl
  have hg : Mono g.left := inferInstanceAs (Mono cosimplicialInclusion.{u})
  let star : AsSmall.{u + 1} AugmentedSimplexCategory := AsSmall.up.obj WithInitial.star
  refine ⟨_, _, g, hg, ComposableArrows.mk₀ star,
    fun W hW hd => (isLocalAlong_iff_restricts g hW).1 (hd F hF),
    leftAnodyne_const_asSmall WithInitial.starInitial, ComposableArrows.ext₀ rfl,
    fun V hV b Z hZ => ?_⟩
  rintro ⟨e, he, hqe, heZ⟩ j
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective j
  let X : AsSmall.{u + 1} (Under R) := y ⨿ (coproductPowers s).obj (AsSmall.down.obj n)
  let leg : s ⟶ X :=
    Sigma.ι (fun _ : Fin ((AsSmall.down.obj n).len + 1) => s) 0 ≫ coprod.inr
  let m : star ⟶ smallAugmentation.{u + 1}.obj n := ⟨WithInitial.starInitial.to _⟩
  let d := (nerve.edgeMk m).map b.left
  let e' : Edge (b.left.app _ (nerveEquiv.symm star)) (V.left.δ 0 e) := Edge.mk e he rfl
  have hqd : (d.map V.hom).edge =
      ComposableArrows.mk₁ ((translateAlgebras s y).map (AsSmall.down.map m)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w b) (op ⦋1⦌))
      (nerve.edgeMk m).edge).trans ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  obtain ⟨h₀, h₁, hd⟩ := exists_homEquiv_eq_of_edge_eq (d.map V.hom) _ hqd
  obtain ⟨h₀', h₁', he'⟩ := exists_homEquiv_eq_of_edge_eq (e'.map V.hom) f hqe
  refine hV.mem_of_factor Z hZ e' d (eqToHom h₁' ≫ (AsSmall.down.map leg).right ≫
    eqToHom h₁.symm) ?_ heZ
  have key : f ≫ (AsSmall.down.map leg).right =
      (translateAlgebras s y).map (AsSmall.down.map m) := by
    exact (Under.w (AsSmall.down.map leg)).trans
      ((Under.w (AsSmall.down.map (coprod.inl : y ⟶ X))).symm.trans (Category.id_comp _))
  refine (congrArg (· ≫ _) he').trans (Eq.trans ?_ hd.symm)
  refine Eq.trans ?_ (congrArg (fun φ => eqToHom h₀ ≫ φ ≫ eqToHom h₁.symm) key)
  simp
  rfl

end DerivedGeometry
