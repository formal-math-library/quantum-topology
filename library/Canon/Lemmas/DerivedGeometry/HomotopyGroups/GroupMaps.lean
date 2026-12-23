import Canon.Lemmas.DerivedGeometry.HomotopyGroups.BasedGroups

/-!
# The maps of homotopy groups of animated algebras are those of their spaces

An edge of a simplex of animated algebras gives a map of the spaces at one variable.  The map of
homotopy groups of the animated algebras is the one that this map induces on the homotopy groups of
the spaces.

## Main results

* `DerivedGeometry.animatedAlgebras.exists_lineMap_homotopyGroupMap_eq`: the map of spaces and the
  maps of homotopy groups.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped Topology

noncomputable section

namespace SSet.PtSimplex

variable {X Y : SSet.{u}} {n : ℕ} {z : X _⦋0⦌}

/-- The sphere of the image of a pointed simplex. -/
theorem sphereMap_comp (f : X ⟶ Y) {s : X.PtSimplex n z} {s' : Y.PtSimplex n (f.app _ z)}
    (h : s'.map = s.map ≫ f) : s'.sphereMap = s.sphereMap ≫ f := by
  refine (s'.eq_sphereMap ?_ fun l => ?_).symm
  · rw [← Category.assoc, s.ι_sphereMap, h]
  · rw [← Category.assoc, s.ι_succ_sphereMap, const_comp]

open Published3 in
/-- The realization of a map takes the class of a pointed simplex to the class of its image. -/
theorem simplicialHomotopyToTop_comp (f : X ⟶ Y) {s : X.PtSimplex n z}
    {s' : Y.PtSimplex n (f.app _ z)} (h : s'.map = s.map ≫ f)
    {γ : GenLoop (Fin n) |X| (realizationPoint z)}
    {γ' : GenLoop (Fin n) |Y| (realizationPoint (f.app _ z))}
    (hγ : ∀ t, γ' t = SSet.toTop.map f (γ t))
    (hs : simplicialHomotopyToTop X n z s.homotopyClass = Quotient.mk _ γ) :
    simplicialHomotopyToTop Y n (f.app _ z) s'.homotopyClass = Quotient.mk _ γ' := by
  obtain ⟨H⟩ := Quotient.exact hs
  refine Quotient.sound ⟨(H.compContinuousMap (SSet.toTop.map f).hom).cast
    (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => (hγ t).symm)⟩
  exact (toTop_map_simplexMap f _ _).trans (congrArg (fun x => simplexMap x _)
    ((yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv h.symm)))

end SSet.PtSimplex

namespace DerivedGeometry.animatedAlgebras

open FurtherNotions SSet SSet.PtSimplex SSet.KanHomotopy InfinityCat Published3

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
  {i j : Fin (m.unop.len + 1)} {n : ℕ}

/-- The morphism of the index of a simplex of animated algebras that an inequality of vertices
gives, at one variable. -/
def lineIndex (h : i ≤ j) : (i, op (⟨1⟩ : PolynomialAlgebraCat k)) ⟶ (j, op ⟨1⟩) :=
  (homOfLE h, 𝟙 _)

/-- The edge of the ∞-category of spaces between the spaces at one variable of two vertices. -/
def lineEdge (h : i ≤ j) : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌ :=
  (simplexValues σ).app (op ⦋1⦌) (nerve.edgeMk (AsSmall.up.map (lineIndex (k := k) h))).edge

/-- The edge gives one map of the spaces at one variable, which acts on the components and on the
classes of maps by composition. -/
theorem exists_map_classElement (h : i ≤ j) : ∃ f : lineValue σ i ⟶ lineValue σ j,
    f ≍ SSet.infinityCategoryOfSpaces.edgeMap (lineEdge σ h) ∧
      (∀ w : (lineValue σ i) _⦋0⦌,
        ((piZeroChain σ).map (homOfLE h)).hom (π₀.mk w) = π₀.mk (f.app _ w)) ∧
      ∀ (K : SSet.{u}) (g : K ⟶ lineValue σ i),
        (((invariantAlgebra (isProductInvariant_homotopyClassesFunctor K)).app m σ).map
          (homOfLE h)).hom (classElement σ i g) = classElement σ j (g ≫ f) := by
  obtain ⟨f, hf, he⟩ := exists_kanHom (simplexValues σ) (lineIndex (k := k) h)
  refine ⟨f.hom, he, fun w => ?_, fun K g => ?_⟩
  · exact congrArg (fun φ => φ (π₀.mk w)) (hf _ isProductInvariant_componentsFunctor.constant)
  · exact (congrArg (fun φ => φ (classOf K g))
      (hf _ (isProductInvariant_homotopyClassesFunctor K).constant)).trans
        (classMap_classOf K f.hom g)

/-- **The maps of homotopy groups of animated algebras are those of their spaces.**  An edge gives
a map `f` of the spaces at one variable.  For every vertex `z` in the component of `0`, the
isomorphisms of the homotopy groups of the spaces at `z` and at its image with the homotopy groups
of the animated algebras, which take a pointed simplex to the class of its sphere, carry the map
that `f` induces to the map of the homotopy groups of the animated algebras. -/
theorem exists_lineMap_homotopyGroupMap_eq (h : i ≤ j) : ∃ f : lineValue σ i ⟶ lineValue σ j,
    f ≍ SSet.infinityCategoryOfSpaces.edgeMap (lineEdge σ h) ∧
      ∀ (n : ℕ) (z : (lineValue σ i) _⦋0⦌), π₀.mk z = (0 : (piZeroChain σ).obj i) →
        ∃ (e : Additive (π_ (n + 1) |lineValue σ i| (realizationPoint z)) ≃+
            homotopyGroup (n + 1) σ i)
          (e' : Additive (π_ (n + 1) |lineValue σ j| (realizationPoint (f.app _ z))) ≃+
            homotopyGroup (n + 1) σ j),
          (∀ s : (lineValue σ i).PtSimplex (n + 1) z,
            (e (.ofMul (simplicialHomotopyToTop _ _ z s.homotopyClass))).1 =
              classElement σ i s.sphereMap) ∧
          (∀ s : (lineValue σ j).PtSimplex (n + 1) (f.app _ z),
            (e' (.ofMul (simplicialHomotopyToTop _ _ _ s.homotopyClass))).1 =
              classElement σ j s.sphereMap) ∧
          ∀ (γ : GenLoop (Fin (n + 1)) |lineValue σ i| (realizationPoint z))
            (γ' : GenLoop (Fin (n + 1)) |lineValue σ j| (realizationPoint (f.app _ z))),
            (∀ t, γ' t = SSet.toTop.map f (γ t)) →
              homotopyGroupMap (n + 1) σ h (e (.ofMul (Quotient.mk _ γ))) =
                e' (.ofMul (Quotient.mk _ γ')) := by
  obtain ⟨f, hf, h₀, hc⟩ := exists_map_classElement σ h
  refine ⟨f, hf, fun n z hz => ?_⟩
  have hz' : π₀.mk (f.app _ z) = (0 : (piZeroChain σ).obj j) :=
    (h₀ z).symm.trans ((congrArg _ hz).trans (map_zero _))
  obtain ⟨e, he, -⟩ := exists_pi_addEquiv_homotopyGroup (n := n) hz
  obtain ⟨e', he', -⟩ := exists_pi_addEquiv_homotopyGroup (n := n) hz'
  have He (s : (lineValue σ i).PtSimplex (n + 1) z) :
      (e (.ofMul (simplicialHomotopyToTop _ _ z s.homotopyClass))).1 =
        classElement σ i s.sphereMap := by
    obtain ⟨p, h₁, h₂, h₃⟩ := he s
    rw [h₃, s.eq_sphereMap h₁ h₂]
  have He' (s : (lineValue σ j).PtSimplex (n + 1) (f.app _ z)) :
      (e' (.ofMul (simplicialHomotopyToTop _ _ _ s.homotopyClass))).1 =
        classElement σ j s.sphereMap := by
    obtain ⟨p, h₁, h₂, h₃⟩ := he' s
    rw [h₃, s.eq_sphereMap h₁ h₂]
  refine ⟨e, e', He, He', fun γ γ' hγ => ?_⟩
  obtain ⟨c, hs⟩ := (simplicialHomotopyToTop_bijective (X := lineValue σ i) (x := z)).2
    (Quotient.mk _ γ)
  obtain ⟨s, rfl⟩ := c.eq_homotopyClass
  let s' : (lineValue σ j).PtSimplex (n + 1) (f.app _ z) :=
    s.comp (RelativeMorphism.ofSimplex₀ f z _ rfl) rfl
  refine Subtype.ext ?_
  rw [← hs, ← simplicialHomotopyToTop_comp f (s' := s') rfl hγ hs, He', sphereMap_comp f rfl, ← hc,
    ← He]
  rfl

end DerivedGeometry.animatedAlgebras
