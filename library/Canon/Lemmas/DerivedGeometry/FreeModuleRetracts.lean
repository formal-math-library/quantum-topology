import Canon.Lemmas.DerivedGeometry.EtaleLift.FreeSquareZero
import Canon.Lemmas.DerivedGeometry.EtaleLift.SplitPair
import Canon.Lemmas.DerivedGeometry.FreeModulePoints

/-!
# Retracts of free modules on components

The components of a retract of a free module of finite rank over an animated algebra are a finitely
generated projective module.  Conversely a pair with discrete values whose components are such a
module is a retract of a free module, by maps over the identity of the algebra.

## Main results

* `DerivedGeometry.animatedModules.finite_and_projective_of_retract`.
* `DerivedGeometry.animatedModules.exists_free_retract`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite MvPolynomial InfinityCat
  InfinityCat.FunctorNerve

noncomputable section

/-- A module that is a retract of a free module of finite rank by semilinear maps is finitely
generated projective. -/
theorem Module.finite_and_projective_of_semilinear_retract {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {m : ℕ} {f f' : A →+* A} (hf : ∀ a, f' (f a) = a)
    (g : M →ₛₗ[f] (Fin m → A)) (g' : (Fin m → A) →ₛₗ[f'] M) (hg : ∀ x, g' (g x) = x) :
    Module.Finite A M ∧ Module.Projective A M := by
  classical
  let s : M →ₗ[A] (Fin m → A) :=
    { toFun := fun x j => f' (g x j)
      map_add' := fun x y => funext fun j => by simp
      map_smul' := fun a x => funext fun j => by simp [hf] }
  let p : (Fin m → A) →ₗ[A] M := Fintype.linearCombination A fun j => g' (Pi.single j 1)
  have h : p ∘ₗ s = LinearMap.id := LinearMap.ext fun x => by
    have hx : g x = ∑ j, g x j • (Pi.single j 1 : Fin m → A) := by
      simp [← Pi.single_smul, Finset.univ_sum_single]
    calc p (s x) = ∑ j, f' (g x j) • g' (Pi.single j 1) := rfl
      _ = g' (∑ j, g x j • (Pi.single j 1 : Fin m → A)) := by simp only [map_sum, g'.map_smulₛₗ]
      _ = x := by rw [← hx, hg]
  exact ⟨.of_surjective p fun x => ⟨s x, LinearMap.congr_fun h x⟩, .of_split s p h⟩

/-- A surjective map onto a projective module, semilinear over an isomorphism of rings, has a
semilinear section. -/
theorem Module.exists_semilinear_section {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module.Projective B N]
    (e : A ≃+* B) {f : A →+* B} (he : ∀ a, f a = e a) (g : M →ₛₗ[f] N)
    (hg : Function.Surjective g) :
    ∃ s : N →+ M, (∀ b x, s (b • x) = e.symm b • s x) ∧ ∀ x, g (s x) = x := by
  let _ : Module B M := Module.compHom M (e.symm : B →+* A)
  let g' : M →ₗ[B] N :=
    { g with
      map_smul' := fun b x => (g.map_smulₛₗ (e.symm b) x).trans
        (congrArg (· • g x) ((he _).trans (e.apply_symm_apply b))) }
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g' LinearMap.id hg
  exact ⟨s, fun b x => s.map_smul b x, LinearMap.congr_fun hs⟩

/-- A retraction, between isomorphic objects. -/
theorem CategoryTheory.Iso.conj_retraction {C : Type*} [Category C] {X Y X' Y' : C} (e : X ≅ X')
    (l : Y ≅ Y') {a : X ⟶ Y} {b : Y ⟶ X} (h : a ≫ b = 𝟙 X) :
    (e.inv ≫ a ≫ l.hom) ≫ l.inv ≫ b ≫ e.hom = 𝟙 X' := by
  simp [reassoc_of% h]

/-- A retraction of functors, on values. -/
theorem CategoryTheory.NatTrans.app_app_of_comp_eq_id {C : Type*} [Category C] {F G : C ⥤ Type u}
    {α : F ⟶ G} {β : G ⟶ F} (h : α ≫ β = 𝟙 F) (c : C) (x : F.obj c) :
    β.app c (α.app c x) = x := by
  simpa using ConcreteCategory.congr_hom (NatTrans.congr_app h c) x

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The restriction of a functor with discrete values has discrete values. -/
theorem exists_pre_eq_valueDiscrete {C D : Type} [Category.{u} C] [Category.{u} D] (G : C ⥤ D)
    {x : ((ihom (opIndex D)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌}
    (h : ∃ w, x = (valueDiscrete Dᵒᵖ).app _ w) :
    ∃ w, ((pre (opIndexMap G)).app SSet.infinityCategoryOfSpaces.{u}).app _ x =
      (valueDiscrete Cᵒᵖ).app _ w := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨F, rfl⟩ := nerveEquiv.symm.surjective w
  refine ⟨ComposableArrows.mk₀ (G.op ⋙ F), ?_⟩
  refine Eq.trans ?_ (discretePresheaves_vertex C (G.op ⋙ F)).symm
  refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex ?_)
  refine (SSet.homOfVertex_pre_app_vertex _ _).trans ?_
  refine (congrArg (fun v => opIndexMap G ≫ SSet.homOfVertex v)
    (discretePresheaves_vertex D F)).trans ?_
  rw [SSet.homOfVertex_diagramVertex_eq]
  rfl

namespace animatedModules

open PolynomialModuleCat

variable {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]

/-- **The components of a retract of a free module of finite rank** are a finitely generated
projective module. -/
theorem finite_and_projective_of_retract {X : (animatedModules k) _⦋0⦌} {m : ℕ}
    {i : SSet.Edge X (free m ((toAlgebra k).app _ X))}
    {r : SSet.Edge (free m ((toAlgebra k).app _ X)) X}
    (c : SSet.Edge.CompStruct i r (SSet.Edge.id X))
    (e : animatedModules.components X ≅ points A M) :
    Module.Finite A M ∧ Module.Projective A M := by
  let l := componentsFreeIso (componentsToAlgebraIso e) m
  have hαβ := e.conj_retraction l
    ((Cotangent.componentsMap_comp c).trans (Cotangent.componentsMap_id X))
  generalize e.inv ≫ Cotangent.componentsMap i ≫ l.hom = α at hαβ
  generalize l.inv ≫ Cotangent.componentsMap r ≫ e.hom = β at hαβ
  obtain ⟨f, g, hα⟩ := exists_map_points α
  obtain ⟨f', g', hβ⟩ := exists_map_points β
  have key : ∀ (a : A) (x : M), f' (f a) = a ∧ g' (g x) = x := fun a x => by
    let y : (MvPolynomial (Fin 1) k →ₐ[k] A) × (Fin 1 → M) := (aeval fun _ => a, fun _ => x)
    have h : β.app (op (⟨⟨1⟩, 1⟩ : PolynomialModuleCat k))
        (α.app (op (⟨⟨1⟩, 1⟩ : PolynomialModuleCat k)) y) = y :=
      NatTrans.app_app_of_comp_eq_id hαβ (op ⟨⟨1⟩, 1⟩) y
    rw [hα ⟨⟨1⟩, 1⟩ y] at h
    replace h := (hβ ⟨⟨1⟩, 1⟩ (f.comp y.1, fun i => g (y.2 i))).symm.trans h
    have h₁ := DFunLike.congr_fun (congrArg Prod.fst h) (MvPolynomial.X 0)
    have h₂ := congrFun (congrArg Prod.snd h) 0
    exact ⟨by simpa [y] using h₁, h₂⟩
  exact Module.finite_and_projective_of_semilinear_retract (fun a => (key a 0).1) g g'
    fun x => (key 0 x).2

/-- The free modules over the algebra of a pair with discrete values have discrete values. -/
theorem exists_free_eq_valueDiscrete {X : (animatedModules k) _⦋0⦌}
    (hX : ∃ w, X.1 = (valueDiscrete (PolynomialModuleCat k)ᵒᵖ).app _ w) (m : ℕ) :
    ∃ w, (free m ((toAlgebra k).app _ X)).1 = (valueDiscrete (PolynomialModuleCat k)ᵒᵖ).app _ w :=
  exists_pre_eq_valueDiscrete (coordinates k m) (exists_pre_eq_valueDiscrete (zeroModule k) hX)

/-- A free module of finite rank maps onto a pair with finitely generated projective components,
with a section on components. -/
theorem exists_edge_free_section [Module.Finite A M] [Module.Projective A M]
    {X : (animatedModules k) _⦋0⦌} (e : animatedModules.components X ≅ points A M) :
    ∃ (m : ℕ) (r : SSet.Edge (free m ((toAlgebra k).app _ X)) X)
      (θ : animatedModules.components X ⟶
        animatedModules.components (free m ((toAlgebra k).app _ X))),
      homotopyHom (r.map (toAlgebra k)) =
          eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X))) ∧
        θ ≫ Cotangent.componentsMap r = 𝟙 _ := by
  obtain ⟨m, w, hw⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let v : (MvPolynomial (Fin 0) k →ₐ[k] A) × (Fin m → M) :=
    (aeval fun i : Fin 0 => i.elim0, w)
  obtain ⟨r, γ, hr, hγ, hrange, hiso⟩ :=
    exists_edge_free_components X (e.inv.app (op (basisPair k m)) v)
  obtain ⟨l⟩ : Nonempty (animatedModules.components (free m ((toAlgebra k).app _ X)) ≅
    points A (Fin m → A)) := ⟨componentsFreeIso (componentsToAlgebraIso e) m⟩
  let Ψ : points (k := k) A (Fin m → A) ⟶ points A M := l.inv ≫ γ ≫ e.hom
  obtain ⟨φ, g, hg⟩ := exists_map_points Ψ
  have : IsIso (Functor.whiskerLeft (zeroModule k).op Ψ) := by
    rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
    infer_instance
  have hbij : Function.Bijective (Ψ.app (op ((zeroModule k).obj ⟨1⟩))) :=
    (isIso_iff_bijective _).1 (inferInstanceAs
      (IsIso ((Functor.whiskerLeft (zeroModule k).op Ψ).app (op ⟨1⟩))))
  have hv : v ∈ Set.range (Ψ.app (op (basisPair k m))) :=
    mem_range_conj l e (X := op (basisPair k m)) v hrange
  obtain ⟨hφ, hgs⟩ := bijective_and_surjective_of_range hg hbij hw hv
  let E := AlgEquiv.ofBijective φ hφ
  obtain ⟨s, hs, hs'⟩ :=
    Module.exists_semilinear_section E.toRingEquiv (fun _ => rfl) g hgs
  let θ : points (k := k) A M ⟶ points A (Fin m → A) := mapPoints (E.symm : A →ₐ[k] A) s hs
  have hθ : θ ≫ Ψ = 𝟙 _ := by
    ext P (x : (P.unop.algebra.Ring →ₐ[k] A) × (Fin P.unop.rank → M))
    refine (hg P.unop ((E.symm : A →ₐ[k] A).comp x.1, fun j => s (x.2 j))).trans ?_
    exact Prod.ext (AlgHom.ext fun p => E.apply_symm_apply (x.1 p)) (funext fun j => hs' (x.2 j))
  refine ⟨m, r, e.hom ≫ θ ≫ l.inv, hr, ?_⟩
  have hr' : Cotangent.componentsMap r = γ := mk₁_injective ((mk₁_arrowBelow _ r).trans hγ)
  rw [hr']
  refine (cancel_mono e.hom).1 ?_
  rw [Category.assoc, Category.assoc, Category.assoc, hθ, Category.comp_id, Category.id_comp]

/-- **A pair with discrete values and finitely generated projective components** is a retract of a
free module of finite rank by maps over the identity of its algebra. -/
theorem exists_free_retract [Module.Finite A M] [Module.Projective A M]
    {X : (animatedModules k) _⦋0⦌}
    (hX : ∃ w, X.1 = (valueDiscrete (PolynomialModuleCat k)ᵒᵖ).app _ w)
    (e : animatedModules.components X ≅ points A M) :
    ∃ (m : ℕ) (i : SSet.Edge X (free m ((toAlgebra k).app _ X)))
      (r : SSet.Edge (free m ((toAlgebra k).app _ X)) X),
      homotopyHom (i.map (toAlgebra k)) =
          eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X)).symm) ∧
        homotopyHom (r.map (toAlgebra k)) =
          eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X))) ∧
        homotopyHom i ≫ homotopyHom r = 𝟙 (homotopyObj X) := by
  have : SSet.Quasicategory (animatedModules k) := inferInstanceAs (SSet.Quasicategory
    (InfinityCat.fullSubcomplex ((ihom (opIndex (PolynomialModuleCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}) _ : SSet.{u + 1}))
  obtain ⟨m, r, θ, hr, hθ⟩ := exists_edge_free_section e
  obtain ⟨i, hi⟩ := exists_edge_pairComponents_of_discrete (exists_free_eq_valueDiscrete hX m) θ
  have hi' : Cotangent.componentsMap i = θ := mk₁_injective ((mk₁_arrowBelow _ i).trans hi)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (homotopyHom i ≫ homotopyHom r)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff i r c).2 hc.symm
  have hir : homotopyHom i ≫ homotopyHom r = 𝟙 (homotopyObj X) := by
    refine hc.symm.trans (Eq.trans ?_ (SSet.Truncated.HomotopyCategory.homMk_id _))
    refine homotopyHom_eq_of_componentsMap hX (e' := SSet.Edge.id X)
      ((Cotangent.componentsMap_comp t).symm.trans ?_)
    rw [hi', hθ, Cotangent.componentsMap_id]
  refine ⟨m, i, r, ?_, hr, hir⟩
  let F := (SSet.hoFunctor.map (toAlgebra k)).toFunctor
  have h := ((F.map_comp _ _).symm.trans (congrArg F.map hir)).trans (F.map_id _)
  change homotopyHom (i.map (toAlgebra k)) ≫ homotopyHom (r.map (toAlgebra k)) = 𝟙 _ at h
  rw [hr] at h
  exact ((comp_eqToHom_iff _ _ _).1 h).trans (Category.id_comp _)

end animatedModules

end DerivedGeometry

end
