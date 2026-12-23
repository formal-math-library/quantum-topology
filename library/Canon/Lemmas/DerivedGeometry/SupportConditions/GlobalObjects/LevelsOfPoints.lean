import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelDiagram
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.PiZeroReflection
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictLevelPoints
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Strict levels from the levels of points

Let `LX` and `LV` be levels of points of `X` and `V` and `LU` any diagram of points of `U`, all
over discrete algebras, with edges at the one point for a map `p`, a section `s` of it up to `h`
and a map `g`.  By the universal property of the levels these edges extend to transformations,
which give natural maps of the algebras of components with the first a section of the second, and
moving the points along the comparison with these algebras makes them points over strict diagrams,
ready for level points of the fibre product.

## Main definitions and results

* `DerivedGeometry.SupportConditions.componentAlgebras`: the algebras of components of a diagram.
* `DerivedGeometry.SupportConditions.exists_levelMaps`: the natural maps of the levels.
* `DerivedGeometry.SupportConditions.exists_levelsOfPoints`: the strict levels.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint IsLevelDiagram)

noncomputable section

/-- An equation of composites in a homotopy category is kept by maps. -/
theorem InfinityCat.homMk_map_comp_eq {X Y : SSet.{u}} (F : X ⟶ Y) {x y y' z : X _⦋0⦌}
    {a : Edge x y} {b : Edge y z} {a' : Edge x y'} {b' : Edge y' z}
    (h : homMk a.toTruncated ≫ homMk b.toTruncated = homMk a'.toTruncated ≫ homMk b'.toTruncated) :
    homMk (a.map F).toTruncated ≫ homMk (b.map F).toTruncated =
      homMk (a'.map F).toTruncated ≫ homMk (b'.map F).toTruncated :=
  let M := SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map F)
  (M.map_comp _ _).symm.trans ((congrArg M.map h).trans (M.map_comp _ _))

/-- Composable edges sent to arrows of a category have composable arrows. -/
theorem InfinityCat.comp_eq_of_map_compStruct {X : SSet.{u}} {D : Type u} [Category.{u} D]
    (G : X ⟶ nerve D) {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (t : Edge.CompStruct a b c) {P Q R : D} {f : P ⟶ Q} {g : Q ⟶ R} {h : P ⟶ R}
    (ha : G.app _ a.edge = ComposableArrows.mk₁ f) (hb : G.app _ b.edge = ComposableArrows.mk₁ g)
    (hc : G.app _ c.edge = ComposableArrows.mk₁ h) : f ≫ g = h :=
  (nerve.nonempty_compStruct_iff f g h).1 ⟨(t.map G).ofEq ha hb hc⟩

/-- Three squares over the sides of a trivial composite make the composite of their other sides
fix the common side. -/
theorem InfinityCat.comp_eq_self_of_squares {D : Type*} [Category D] {O O₁ O₂ T T₁ T₂ : D}
    {a : O ⟶ O₁} {b : O₁ ⟶ O₂} {c : O₂ ⟶ O} {l : O ⟶ T} {l₁ : O₁ ⟶ T₁} {l₂ : O₂ ⟶ T₂}
    {s : T ⟶ T₁} {t : T₁ ⟶ T₂} {r : T₂ ⟶ T} (hs : a ≫ l₁ = l ≫ s) (ht : b ≫ l₂ = l₁ ≫ t)
    (hr : c ≫ l = l₂ ≫ r) (h : a ≫ b ≫ c = 𝟙 O) : l ≫ (s ≫ t) ≫ r = l := by
  rw [← Category.assoc, ← Category.assoc, ← hs, Category.assoc a, ← ht]
  simp only [Category.assoc]
  rw [← hr, reassoc_of% h]

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k]

variable (k) in
/-- The algebra of components, in the category with lifted morphisms. -/
abbrev liftedPiZero : animatedAlgebras k ⟶ nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) :=
  animatedAlgebras.piZero k ≫ (RelativeLocalization.nerveDownIso (CommAlgCat.{u} k)).inv

section

variable {J : Type (u + 1)} [SmallCategory J]

/-- The algebras of components of a diagram. -/
def componentAlgebras (θ : nerve J ⟶ animatedAlgebras k) : J ⥤ CommAlgCat.{u} k :=
  functorOfNerveMap (θ ≫ liftedPiZero k) ⋙ ULiftHom.down

/-- They are its components. -/
theorem nerveMap_componentAlgebras (θ : nerve J ⟶ animatedAlgebras k) :
    nerveMap (componentAlgebras θ ⋙ ULiftHom.up.{u, u + 1, u + 1}) = θ ≫ liftedPiZero k :=
  nerveMap_functorOfNerveMap (θ ≫ liftedPiZero k)

/-- A homotopy of diagrams gives a natural map of their algebras of components. -/
theorem exists_componentMap (H : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k)
    {θ θ' : nerve J ⟶ animatedAlgebras k} (h₀ : ι₀ ≫ H = θ) (h₁ : ι₁ ≫ H = θ') :
    ∃ η : componentAlgebras θ ⟶ componentAlgebras θ',
      InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
        H ≫ liftedPiZero k := by
  let α := homotopyTransformation (H ≫ liftedPiZero k)
    (F := componentAlgebras θ ⋙ ULiftHom.up.{u, u + 1, u + 1})
    (F' := componentAlgebras θ' ⋙ ULiftHom.up.{u, u + 1, u + 1})
    (by rw [nerveMap_componentAlgebras, ← h₀, Category.assoc])
    (by rw [nerveMap_componentAlgebras, ← h₁, Category.assoc])
  exact ⟨Functor.whiskerRight α ULiftHom.down, (eq_nerveHomotopy _ _ _).symm⟩

/-- The map at an object is the image of the component. -/
theorem app_component_componentMap {H : nerve J ⊗ Δ[1] ⟶ animatedAlgebras k}
    {θ θ' : nerve J ⟶ animatedAlgebras k} {η : componentAlgebras θ ⟶ componentAlgebras θ'}
    (h : InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
        H ≫ liftedPiZero k)
    (j : J) :
    (liftedPiZero k).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ H)) =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (η.app j)) := by
  have e := component_nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) j
  rw [h, ← Category.assoc, SSet.yonedaEquiv_comp] at e
  exact e

end

variable {X U V : Prestack k} (s : X ⟶ V) (p : V ⟶ X) (g : U ⟶ V)
  {LX : nerve SmallIndex.{u} ⟶ X.points} {LV : nerve SmallIndex.{u} ⟶ V.points}
  (LU : nerve SmallIndex.{u} ⟶ U.points)
  (h : X.points ⊗ Δ[1] ⟶ X.points) (h₀ : ι₀ ≫ h = Prestack.Hom.points (s ≫ p))
  (h₁ : ι₁ ≫ h = 𝟙 X.points) (hh : h ≫ X.proj = fst _ _ ≫ X.proj)
  (a : Edge (LX.app (op ⦋0⦌) onePoint) ((LV ≫ Prestack.Hom.points p).app (op ⦋0⦌) onePoint))
  (e : Edge (LV.app (op ⦋0⦌) onePoint) ((LX ≫ Prestack.Hom.points s).app (op ⦋0⦌) onePoint))
  (c : Edge (LV.app (op ⦋0⦌) onePoint) ((LU ≫ Prestack.Hom.points g).app (op ⦋0⦌) onePoint))

include hh in
/-- **The transformations of the levels, and the natural maps of their algebras.**  The map of
`p` is a section of that of `s` when this holds at the one-point set. -/
theorem exists_levelMaps [Quasicategory X.points] [Quasicategory V.points]
    (hX : IsLevelDiagram LX) (hV : IsLevelDiagram LV)
    (hae : homMk a.toTruncated ≫ homMk (e.map (Prestack.Hom.points p)).toTruncated ≫
      homMk (component h h₀ h₁ (LX.app (op ⦋0⦌) onePoint)).toTruncated = 𝟙 _) :
    ∃ (Hσ : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ X.points)
      (Hε Hγ : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ V.points)
      (σ : componentAlgebras (LX ≫ X.proj) ⟶ componentAlgebras (LV ≫ V.proj))
      (ε : componentAlgebras (LV ≫ V.proj) ⟶ componentAlgebras (LX ≫ X.proj))
      (γ : componentAlgebras (LV ≫ V.proj) ⟶ componentAlgebras (LU ≫ U.proj)),
      σ ≫ ε = 𝟙 _ ∧
      (∃ (u₀ : ι₀ ≫ Hσ = LX) (u₁ : ι₁ ≫ Hσ = LV ≫ Prestack.Hom.points p),
        homMk (component Hσ u₀ u₁ onePoint).toTruncated = homMk a.toTruncated) ∧
      (∃ (u₀ : ι₀ ≫ Hε = LV) (u₁ : ι₁ ≫ Hε = LX ≫ Prestack.Hom.points s),
        homMk (component Hε u₀ u₁ onePoint).toTruncated = homMk e.toTruncated) ∧
      (∃ (u₀ : ι₀ ≫ Hγ = LV) (u₁ : ι₁ ≫ Hγ = LU ≫ Prestack.Hom.points g),
        homMk (component Hγ u₀ u₁ onePoint).toTruncated = homMk c.toTruncated) ∧
      InfinityCat.nerveHomotopy (Functor.whiskerRight σ ULiftHom.up.{u, u + 1, u + 1}) =
        Hσ ≫ X.proj ≫ liftedPiZero k ∧
      InfinityCat.nerveHomotopy (Functor.whiskerRight ε ULiftHom.up.{u, u + 1, u + 1}) =
        Hε ≫ V.proj ≫ liftedPiZero k ∧
      InfinityCat.nerveHomotopy (Functor.whiskerRight γ ULiftHom.up.{u, u + 1, u + 1}) =
        Hγ ≫ V.proj ≫ liftedPiZero k := by
  obtain ⟨Hσ, σ₀, σ₁, hσ⟩ := hX.exists_transformation _ a
  obtain ⟨Hε, ε₀, ε₁, hε⟩ := hV.exists_transformation _ e
  obtain ⟨Hγ, γ₀, γ₁, hγ⟩ := hV.exists_transformation _ c
  obtain ⟨σ, hσn⟩ := exists_componentMap (Hσ ≫ X.proj) (θ := LX ≫ X.proj) (θ' := LV ≫ V.proj)
    (by rw [← Category.assoc, σ₀])
    (by rw [← Category.assoc, σ₁, Category.assoc, Prestack.Hom.points_proj])
  obtain ⟨ε, hεn⟩ := exists_componentMap (Hε ≫ V.proj) (θ := LV ≫ V.proj) (θ' := LX ≫ X.proj)
    (by rw [← Category.assoc, ε₀])
    (by rw [← Category.assoc, ε₁, Category.assoc, Prestack.Hom.points_proj])
  obtain ⟨γ, hγn⟩ := exists_componentMap (Hγ ≫ V.proj) (θ := LV ≫ V.proj) (θ' := LU ≫ U.proj)
    (by rw [← Category.assoc, γ₀])
    (by rw [← Category.assoc, γ₁, Category.assoc, Prestack.Hom.points_proj])
  refine ⟨Hσ, Hε, Hγ, σ, ε, γ, ?_, ⟨σ₀, σ₁, hσ⟩, ⟨ε₀, ε₁, hε⟩, ⟨γ₀, γ₁, hγ⟩, hσn.trans
    (Category.assoc _ _ _), hεn.trans (Category.assoc _ _ _), hγn.trans (Category.assoc _ _ _)⟩
  ext T : 2
  let T₀ : (nerve SmallIndex.{u}) _⦋0⦌ := nerveEquiv.symm T
  let sT := component Hσ σ₀ σ₁ T₀
  let eT := (component Hε ε₀ ε₁ T₀).map (Prestack.Hom.points p)
  let hT := component h h₀ h₁ (LX.app (op ⦋0⦌) T₀)
  obtain ⟨g₁, hg₁⟩ := TwoCells.exists_homMk_eq (homMk sT.toTruncated ≫ homMk eT.toTruncated)
  obtain ⟨g₂, hg₂⟩ := TwoCells.exists_homMk_eq (homMk g₁.toTruncated ≫ homMk hT.toTruncated)
  -- the composite fixes the maps from the one-point set
  have hid : homMk g₂.toTruncated = 𝟙 _ := by
    refine (hX.homMk_ext T _ g₂ (Edge.id _) fun θ => ?_).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
    refine Eq.trans ?_ ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _).symm))
    let lx := (nerve.edgeMk θ).map LX
    have hep : homMk ((component Hε ε₀ ε₁ onePoint).map (Prestack.Hom.points p)).toTruncated =
        homMk (e.map (Prestack.Hom.points p)).toTruncated :=
      congrArg (SSet.Truncated.mapHomotopyCategory
        ((SSet.truncation 2).map (Prestack.Hom.points p))).map hε
    refine (congrArg (homMk lx.toTruncated ≫ ·) (hg₂.trans (congrArg (· ≫ _) hg₁))).trans ?_
    exact InfinityCat.comp_eq_self_of_squares (homMk_component_square Hσ σ₀ σ₁ (nerve.edgeMk θ))
      (homMk_map_comp_eq (Prestack.Hom.points p)
        (homMk_component_square Hε ε₀ ε₁ (nerve.edgeMk θ)))
      (homMk_component_square h h₀ h₁ lx)
      (by rw [hσ, hep]; exact hae)
  -- its image is the composite of the maps
  let G := X.proj ≫ liftedPiZero k
  let A := (componentAlgebras (LX ≫ X.proj) ⋙ ULiftHom.up.{u, u + 1, u + 1}).obj T
  have hu : G.app (op ⦋0⦌) (LX.app (op ⦋0⦌) T₀) = nerveEquiv.symm A := by
    change ((LX ≫ X.proj) ≫ liftedPiZero k).app (op ⦋0⦌) T₀ = _
    rw [← nerveMap_componentAlgebras]
    exact ComposableArrows.ext₀ rfl
  have hone : G.app (op ⦋1⦌) (Edge.id (LX.app (op ⦋0⦌) T₀)).edge =
      ComposableArrows.mk₁ (𝟙 A) := by
    rw [Edge.id_edge, σ_naturality_apply, hu]
    exact ((congrArg Edge.edge (nerve.edgeMk_id A)).trans (Edge.id_edge _)).symm
  have hh' : G.app (op ⦋1⦌) hT.edge = ComposableArrows.mk₁ (𝟙 A) := by
    refine Eq.trans ?_ hone
    refine congrArg ((liftedPiZero k).app (op ⦋1⦌)) ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hh, lift_fst_assoc, SSet.yonedaEquiv_comp]
    exact congrArg (X.proj.app (op ⦋1⦌))
      ((InfinityCat.const_app_edge _ (SSet.yonedaEquiv (𝟙 Δ[1]))).trans (Edge.id_edge _).symm)
  obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff sT eT g₁).2 hg₁.symm
  obtain ⟨t₂⟩ := (TwoCells.nonempty_compStruct_iff g₁ hT g₂).2 hg₂.symm
  obtain ⟨t₃⟩ := (TwoCells.nonempty_compStruct_iff g₂ (Edge.id _) (Edge.id _)).2
    ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans (hid.trans (SSet.Truncated.HomotopyCategory.homMk_id _).symm)))
  have hs : G.app (op ⦋1⦌) sT.edge =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (σ.app T)) :=
    (congrArg ((liftedPiZero k).app (op ⦋1⦌)) (SSet.yonedaEquiv_comp _ _).symm).trans
      (by rw [Category.assoc]; exact app_component_componentMap hσn T)
  have he : G.app (op ⦋1⦌) eT.edge =
      ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (ε.app T)) := by
    refine Eq.trans ?_ (app_component_componentMap hεn T)
    refine congrArg ((liftedPiZero k).app (op ⦋1⦌)) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj p)
      (op ⦋1⦌)) _).trans ?_
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
  have hu' : G.app (op ⦋0⦌)
      ((Prestack.Hom.points (s ≫ p)).app (op ⦋0⦌) (LX.app (op ⦋0⦌) T₀)) = nerveEquiv.symm A :=
    (congrArg ((liftedPiZero k).app (op ⦋0⦌)) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.Hom.points_proj (s ≫ p)) (op ⦋0⦌)) _)).trans hu
  have arrow : ∀ {P Q : ULiftHom.{u + 1} (CommAlgCat.{u} k)}
      (E : Edge (X := nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k))) (nerveEquiv.symm P)
        (nerveEquiv.symm Q)), ∃ f : P ⟶ Q, E.edge = ComposableArrows.mk₁ f := fun E =>
    ⟨_, ((nerve.mk₁_homEquiv_apply E).trans (ComposableArrows.mk₁_hom _)).symm⟩
  obtain ⟨φ, hφ⟩ := arrow ((g₁.map G).ofEq hu hu')
  obtain ⟨ψ, hψ⟩ := arrow ((g₂.map G).ofEq hu hu)
  have k₁ := InfinityCat.comp_eq_of_map_compStruct G t₁ hs he hφ
  have k₂ := InfinityCat.comp_eq_of_map_compStruct G t₂ hφ hh' hψ
  have k₃ := InfinityCat.comp_eq_of_map_compStruct G t₃ hψ hone hone
  rw [Category.comp_id] at k₂ k₃
  exact congrArg ULift.down (k₁.trans (k₂.trans k₃))

/-- The map at an object is the image of any edge with the class of the component. -/
theorem mk₁_app_eq {J : Type (u + 1)} [SmallCategory J] {W : Prestack k} [Quasicategory W.points]
    {H : nerve J ⊗ Δ[1] ⟶ W.points} {L L' : nerve J ⟶ W.points} {u₀ : ι₀ ≫ H = L}
    {u₁ : ι₁ ≫ H = L'} {θ θ' : nerve J ⟶ animatedAlgebras k}
    {η : componentAlgebras θ ⟶ componentAlgebras θ'}
    (hη : InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ W.proj ≫ liftedPiZero k) (j : J)
    {e : Edge (L.app (op ⦋0⦌) (nerveEquiv.symm j)) (L'.app (op ⦋0⦌) (nerveEquiv.symm j))}
    (he : homMk (component H u₀ u₁ (nerveEquiv.symm j)).toTruncated = homMk e.toTruncated) :
    ComposableArrows.mk₁ (ULiftHom.up.{u, u + 1, u + 1}.map (η.app j)) =
      (W.proj ≫ liftedPiZero k).app (op ⦋1⦌) e.edge := by
  have hη' : InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
      (H ≫ W.proj) ≫ liftedPiZero k := hη.trans (Category.assoc _ _ _).symm
  have h₂ := app_component_componentMap hη' j
  have h₃ := app_edge_eq_of_homMk_eq (W.proj ≫ liftedPiZero k) he
  have h₄ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ H ≫ W.proj) =
      W.proj.app (op ⦋1⦌) (component H u₀ u₁ (nerveEquiv.symm j)).edge := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  rw [h₄] at h₂
  rw [← h₂]
  exact h₃

/-- A diagram over algebras without higher homotopy, in the discrete objects. -/
def liftDiscrete {K : SSet.{u + 1}} (θ : K ⟶ animatedAlgebras k)
    (hθ : ∀ z, animatedAlgebras.IsTruncated 0 (θ.app (op ⦋0⦌) z)) :
    K ⟶ (discreteObjects k : SSet.{u + 1}) :=
  Subcomplex.lift θ (range_le_fullSubcomplex _ fun z => (mem_discreteAnimatedObjects_iff k _).2
    ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (θ.app (op ⦋0⦌) z).2,
      (animatedAlgebras.isTruncated_zero_iff _).1 (hθ z)⟩)

variable (Φ : (discreteObjects k : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
  (hΦ₀ : ι₀ ≫ Φ = (discreteObjects k).ι)
  (hΦ₁ : ι₁ ≫ Φ = (discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
    animatedAlgebras.ofAlgebraFunctor k)

include hΦ₀ hΦ₁ in
/-- **Points over discrete algebras move to their algebras of components.** -/
theorem exists_discreteDiagram {J : Type (u + 1)} [SmallCategory J] {W : Prestack k}
    (L : nerve J ⟶ W.points) (hL : ∀ z, animatedAlgebras.IsTruncated 0 ((L ≫ W.proj).app _ z)) :
    ∃ x : nerve J ⟶ W.points,
      x ≫ W.proj = nerveMap (componentAlgebras (L ≫ W.proj) ⋙ ULiftHom.up.{u, u + 1, u + 1}) ≫
        discretePoints k ∧
      TransportsTo W.proj (liftDiscrete (L ≫ W.proj) hL ▷ Δ[1] ≫ Φ) L x := by
  have hι : liftDiscrete (L ≫ W.proj) hL ≫ (discreteObjects k).ι = L ≫ W.proj :=
    Subcomplex.lift_ι _ _
  obtain ⟨H, hH₀, hH⟩ := leftFibrations.exists_lift_from_zero W.property
    (liftDiscrete (L ≫ W.proj) hL ▷ Δ[1] ≫ Φ) L (by rw [ι₀_comp_assoc, hΦ₀]; exact hι.symm)
  refine ⟨ι₁ ≫ H, ?_, by have t := TransportsTo.of_lift H hH; rwa [hH₀] at t⟩
  rw [Category.assoc, hH, ι₁_comp_assoc, hΦ₁, reassoc_of% hι, nerveMap_componentAlgebras]
  rfl

include hΦ₀ hΦ₁ in
/-- **A transformation of points transports the moved points along its natural map.** -/
theorem transportsTo_levelMap {J : Type (u + 1)} [SmallCategory J] {W : Prestack k}
    {L L' x x' : nerve J ⟶ W.points} {θ θ' : nerve J ⟶ animatedAlgebras k}
    (hθ : ∀ z, animatedAlgebras.IsTruncated 0 (θ.app (op ⦋0⦌) z))
    (hθ' : ∀ z, animatedAlgebras.IsTruncated 0 (θ'.app (op ⦋0⦌) z))
    (H : nerve J ⊗ Δ[1] ⟶ W.points) (h₀ : ι₀ ≫ H = L) (h₁ : ι₁ ≫ H = L')
    (e₀ : L ≫ W.proj = θ) (e₁ : L' ≫ W.proj = θ')
    {η : componentAlgebras θ ⟶ componentAlgebras θ'}
    (hη : InfinityCat.nerveHomotopy (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) =
      H ≫ W.proj ≫ liftedPiZero k)
    (hx : TransportsTo W.proj (liftDiscrete θ hθ ▷ Δ[1] ≫ Φ) L x)
    (hx' : TransportsTo W.proj (liftDiscrete θ' hθ' ▷ Δ[1] ≫ Φ) L' x') :
    TransportsTo W.proj (InfinityCat.nerveHomotopy
      (Functor.whiskerRight η ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k) x x' := by
  have hH : ∀ z, animatedAlgebras.IsTruncated 0 ((H ≫ W.proj).app (op ⦋0⦌) z) := by
    rintro ⟨z, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have key : ∀ (j : nerve J ⟶ nerve J ⊗ Δ[1]) (θ : nerve J ⟶ animatedAlgebras k),
        j ≫ H ≫ W.proj = θ → (∀ z, animatedAlgebras.IsTruncated 0 (θ.app (op ⦋0⦌) z)) →
          animatedAlgebras.IsTruncated 0 ((H ≫ W.proj).app (op ⦋0⦌) (j.app (op ⦋0⦌) z)) := by
      rintro j θ rfl h
      exact h z
    fin_cases i
    · convert key ι₀ θ (by rw [reassoc_of% h₀, e₀]) hθ using 2
      exact congrArg ((H ≫ W.proj).app (op ⦋0⦌)) (Prod.ext rfl (SSet.const_app_vertex _ z).symm)
    · convert key ι₁ θ' (by rw [reassoc_of% h₁, e₁]) hθ' using 2
      exact congrArg ((H ≫ W.proj).app (op ⦋0⦌)) (Prod.ext rfl (SSet.const_app_vertex _ z).symm)
  let S := liftDiscrete (H ≫ W.proj) hH
  have hS : S ≫ (discreteObjects k).ι = H ≫ W.proj := Subcomplex.lift_ι _ _
  have ends : ∀ (j : nerve J ⟶ nerve J ⊗ Δ[1]) (θ : nerve J ⟶ animatedAlgebras k)
      (hθ : ∀ z, animatedAlgebras.IsTruncated 0 (θ.app (op ⦋0⦌) z)),
      j ≫ H ≫ W.proj = θ → j ≫ S = liftDiscrete θ hθ := fun j θ hθ h =>
    (cancel_mono (discreteObjects k).ι).1
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hS).trans
        (h.trans (Subcomplex.lift_ι _ _).symm)))
  have := TransportsTo.naturality (q := W.proj) W.property (S ▷ Δ[1] ≫ Φ) (z := L) (z' := L')
    (z₁ := x) (z₁' := x')
    (by rw [ι₀_comp_assoc, hΦ₀, hS]; exact h₀ ▸ h₁ ▸ TransportsTo.of_lift H rfl)
    (by rw [← comp_whiskerRight_assoc, ends ι₀ θ hθ (by rw [reassoc_of% h₀, e₀])]; exact hx)
    (by rw [← comp_whiskerRight_assoc, ends ι₁ θ' hθ' (by rw [reassoc_of% h₁, e₁])]; exact hx')
  rw [ι₁_comp_assoc, hΦ₁, reassoc_of% hS] at this
  rw [hη]
  exact this

include hh in
/-- **The strict levels.**  Levels of points over discrete algebras, with compatible edges at the
one-point set, give points over strict diagrams of algebras transported along natural maps, the
first a section of the second, with the transformations of points over them (`mk₁_app_eq` gives
the values of the maps). -/
theorem exists_levelsOfPoints [Quasicategory X.points] [Quasicategory V.points]
    (hX : IsLevelDiagram LX) (hV : IsLevelDiagram LV)
    (hae : homMk a.toTruncated ≫ homMk (e.map (Prestack.Hom.points p)).toTruncated ≫
      homMk (component h h₀ h₁ (LX.app (op ⦋0⦌) onePoint)).toTruncated = 𝟙 _)
    (hΦ₀ : ι₀ ≫ Φ = (discreteObjects k).ι)
    (hΦ₁ : ι₁ ≫ Φ = (discreteObjects k).ι ≫ animatedAlgebras.piZero k ≫
      animatedAlgebras.ofAlgebraFunctor k)
    (tX : ∀ z, animatedAlgebras.IsTruncated 0 ((LX ≫ X.proj).app _ z))
    (tV : ∀ z, animatedAlgebras.IsTruncated 0 ((LV ≫ V.proj).app _ z))
    (tU : ∀ z, animatedAlgebras.IsTruncated 0 ((LU ≫ U.proj).app _ z)) :
    ∃ (σ : componentAlgebras (LX ≫ X.proj) ⟶ componentAlgebras (LV ≫ V.proj))
      (ε : componentAlgebras (LV ≫ V.proj) ⟶ componentAlgebras (LX ≫ X.proj))
      (γ : componentAlgebras (LV ≫ V.proj) ⟶ componentAlgebras (LU ≫ U.proj))
      (x : nerve SmallIndex.{u} ⟶ X.points) (v : nerve SmallIndex.{u} ⟶ V.points)
      (w : nerve SmallIndex.{u} ⟶ U.points),
      σ ≫ ε = 𝟙 _ ∧
      x ≫ X.proj = nerveMap (componentAlgebras (LX ≫ X.proj) ⋙ ULiftHom.up.{u, u + 1, u + 1}) ≫
        discretePoints k ∧
      v ≫ V.proj = nerveMap (componentAlgebras (LV ≫ V.proj) ⋙ ULiftHom.up.{u, u + 1, u + 1}) ≫
        discretePoints k ∧
      w ≫ U.proj = nerveMap (componentAlgebras (LU ≫ U.proj) ⋙ ULiftHom.up.{u, u + 1, u + 1}) ≫
        discretePoints k ∧
      TransportsTo X.proj (liftDiscrete (LX ≫ X.proj) tX ▷ Δ[1] ≫ Φ) LX x ∧
      TransportsTo V.proj (liftDiscrete (LV ≫ V.proj) tV ▷ Δ[1] ≫ Φ) LV v ∧
      TransportsTo U.proj (liftDiscrete (LU ≫ U.proj) tU ▷ Δ[1] ≫ Φ) LU w ∧
      TransportsTo V.proj (InfinityCat.nerveHomotopy
        (Functor.whiskerRight ε ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k) v
        (x ≫ Prestack.Hom.points s) ∧
      TransportsTo V.proj (InfinityCat.nerveHomotopy
        (Functor.whiskerRight γ ULiftHom.up.{u, u + 1, u + 1}) ≫ discretePoints k) v
        (w ≫ Prestack.Hom.points g) ∧
      (∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ X.points) (u₀ : ι₀ ≫ H = LX)
        (u₁ : ι₁ ≫ H = LV ≫ Prestack.Hom.points p),
        homMk (component H u₀ u₁ onePoint).toTruncated = homMk a.toTruncated ∧
        InfinityCat.nerveHomotopy (Functor.whiskerRight σ ULiftHom.up.{u, u + 1, u + 1}) =
          H ≫ X.proj ≫ liftedPiZero k) ∧
      (∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ V.points) (u₀ : ι₀ ≫ H = LV)
        (u₁ : ι₁ ≫ H = LX ≫ Prestack.Hom.points s),
        homMk (component H u₀ u₁ onePoint).toTruncated = homMk e.toTruncated ∧
        InfinityCat.nerveHomotopy (Functor.whiskerRight ε ULiftHom.up.{u, u + 1, u + 1}) =
          H ≫ V.proj ≫ liftedPiZero k) ∧
      (∃ (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ V.points) (u₀ : ι₀ ≫ H = LV)
        (u₁ : ι₁ ≫ H = LU ≫ Prestack.Hom.points g),
        homMk (component H u₀ u₁ onePoint).toTruncated = homMk c.toTruncated ∧
        InfinityCat.nerveHomotopy (Functor.whiskerRight γ ULiftHom.up.{u, u + 1, u + 1}) =
          H ≫ V.proj ≫ liftedPiZero k) := by
  obtain ⟨Hσ, Hε, Hγ, σ, ε, γ, hσε, ⟨σ₀, σ₁, hσ⟩, ⟨ε₀, ε₁, hε⟩, ⟨γ₀, γ₁, hγ⟩, hσn, hεn, hγn⟩ :=
    exists_levelMaps s p g LU h h₀ h₁ hh a e c hX hV hae
  obtain ⟨x, hx, tx⟩ := exists_discreteDiagram Φ hΦ₀ hΦ₁ LX tX
  obtain ⟨v, hv, tv⟩ := exists_discreteDiagram Φ hΦ₀ hΦ₁ LV tV
  obtain ⟨w, hw, tw⟩ := exists_discreteDiagram Φ hΦ₀ hΦ₁ LU tU
  refine ⟨σ, ε, γ, x, v, w, hσε, hx, hv, hw, tx, tv, tw,
    transportsTo_levelMap Φ hΦ₀ hΦ₁ tV tX Hε ε₀ ε₁ rfl
      (by rw [Category.assoc, Prestack.Hom.points_proj]) hεn tv
      (tx.map (Prestack.Hom.points_proj s)),
    transportsTo_levelMap Φ hΦ₀ hΦ₁ tV tU Hγ γ₀ γ₁ rfl
      (by rw [Category.assoc, Prestack.Hom.points_proj]) hγn tv
      (tw.map (Prestack.Hom.points_proj g)),
    ⟨Hσ, σ₀, σ₁, hσ, hσn⟩, ⟨Hε, ε₀, ε₁, hε, hεn⟩, ⟨Hγ, γ₀, γ₁, hγ, hγn⟩⟩

end DerivedGeometry.SupportConditions
