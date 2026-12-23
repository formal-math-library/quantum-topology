import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductCover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesBaseChange
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Smooth.Pi

/-!
# Smoothness into a finite product

A map into a finite product of rings is smooth when its components are.  For animated algebras, a
map `A → B` is smooth when there are flat maps out of `B` that together identify `π₀ B` with a
product and whose composites with it are smooth.

## Main results

* `RingHom.smooth_of_bijective_pi_of_comp`.
* `DerivedGeometry.animatedAlgebras.IsSmooth.of_bijective_pi`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

/-- A map into a finite product of rings is smooth when its components are. -/
theorem RingHom.smooth_of_bijective_pi_of_comp {ι : Type} [Fintype ι] {R S : Type u} [CommRing R]
    [CommRing S] {T : ι → Type u} [∀ i, CommRing (T i)] {ψ : R →+* S} {ρ : ∀ i, S →+* T i}
    {φ : ∀ i, R →+* T i} (hρ : Function.Bijective fun s i => ρ i s)
    (hc : ∀ i r, ρ i (ψ r) = φ i r) (h : ∀ i, (φ i).Smooth) : ψ.Smooth := by
  let e : S ≃+* ∀ i, T i := RingEquiv.ofBijective (RingHom.pi ρ) hρ
  let := fun i => (φ i).toAlgebra
  have : ∀ i, Algebra.Smooth R (T i) := h
  have : Algebra.Smooth R (∀ i, T i) := ⟨inferInstance, inferInstance⟩
  have h₁ : (algebraMap R (∀ i, T i)).Smooth := RingHom.smooth_algebraMap.2 inferInstance
  have h₂ := RingHom.Smooth.respectsIso.1 _ e.symm h₁
  rwa [show e.symm.toRingHom.comp (algebraMap R (∀ i, T i)) = ψ from
    RingHom.ext fun r => e.symm_apply_eq.2 (funext fun i => (hc i r).symm)] at h₂

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The map at an object of equal diagrams, followed by a map of a thin category, is up to
equalities of objects the morphism of an edge of the nerve. -/
private theorem eqToHom_app_comp_map {E J : Type*} [Category E] [Preorder J] {C₁ : Fin 2 ⥤ E}
    {C : J ⥤ E} {θ₁ θ₀ : Fin 2 ⥤ J} (h₁ : C₁ = θ₁ ⋙ C) {x y : ComposableArrows E 0}
    (e : (nerve E).Edge x y) (h₀ : (e.edge : ComposableArrows E 1) = θ₀ ⋙ C)
    (hθ : θ₁.obj 1 = θ₀.obj 0) (f : θ₁.obj 1 ⟶ θ₀.obj 1) (A : C₁.obj 1 = nerveEquiv x)
    (B : nerveEquiv y = C.obj (θ₀.obj 1)) :
    (eqToHom h₁).app 1 ≫ C.map f = eqToHom A ≫ nerve.homEquiv e ≫ eqToHom B := by
  have h := Functor.congr_hom h₀ (homOfLE (Fin.zero_le (1 : Fin 2)))
  rw [nerve.homEquiv_apply, show e.edge.hom = _ from h, Functor.comp_map,
    Subsingleton.elim f (eqToHom hθ ≫ θ₀.map (homOfLE (Fin.zero_le (1 : Fin 2)))),
    Functor.map_comp, eqToHom_map, eqToHom_app]
  simp

/-- The map at an object of equal diagrams, one of them restricted along a functor. -/
def pointHom {J J' E : Type*} [Category J] [Category J'] [Category E] {C' : J' ⥤ E} {C : J ⥤ E}
    {θ : J' ⥤ J} (hC : C' = θ ⋙ C) (l : J') : C'.obj l ⟶ C.obj (θ.obj l) :=
  (eqToHom hC).app l

/-- The maps at the objects of equal diagrams are natural. -/
private theorem pointHom_naturality {J J' E : Type*} [Category J] [Category J'] [Category E]
    [Quiver.IsThin J] {C' : J' ⥤ E} {C : J ⥤ E} {θ : J' ⥤ J} (hC : C' = θ ⋙ C) {l l' : J'}
    (h : l ⟶ l') (h' : θ.obj l ⟶ θ.obj l') :
    C'.map h ≫ pointHom hC l' = pointHom hC l ≫ C.map h' := by
  subst hC
  obtain rfl : h' = θ.map h := Subsingleton.elim _ _
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The maps at the objects of equal diagrams of algebras are bijective. -/
private theorem bijective_pointHom {J J' : Type*} [Category J] [Category J']
    {C' : J' ⥤ CommAlgCat.{u} k} {C : J ⥤ CommAlgCat.{u} k} {θ : J' ⥤ J} (hC : C' = θ ⋙ C)
    (l : J') : Function.Bijective (pointHom hC l).hom := by
  subst hC
  exact Function.bijective_id

/-- Equal diagrams of algebras with equal maps between them agree at each object, along the
equalities. -/
private theorem exists_pointwise_of_heq {J J' : Type*} [Category J] [Category J']
    {C' S' : J' ⥤ CommAlgCat.{u} k} {C S : J ⥤ CommAlgCat.{u} k} {θ : J' ⥤ J}
    (hC : C' = θ ⋙ C) (hS : S' = θ ⋙ S) {c' : C' ⟶ S'} {e' : S' ⟶ C'} {c : C ⟶ S} {e : S ⟶ C}
    (hc : c' ≍ Functor.whiskerLeft θ c) (he : e' ≍ Functor.whiskerLeft θ e) :
    ∃ w : ∀ l, S'.obj l ⟶ S.obj (θ.obj l),
      (∀ l, Function.Bijective (w l).hom ∧ Function.Bijective (pointHom hC l).hom ∧
        (∀ r, (w l).hom ((c'.app l).hom r) = (c.app (θ.obj l)).hom ((pointHom hC l).hom r)) ∧
        ∀ x, (pointHom hC l).hom ((e'.app l).hom x) = (e.app (θ.obj l)).hom ((w l).hom x)) ∧
      ∀ (l l' : J') (h : l ⟶ l') x,
        (w l').hom ((S'.map h).hom x) = (S.map (θ.map h)).hom ((w l).hom x) := by
  subst hC hS
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq he
  exact ⟨fun l => 𝟙 _, fun l => ⟨Function.bijective_id, Function.bijective_id, fun _ => rfl,
    fun _ => rfl⟩, fun _ _ _ _ => rfl⟩

/-- Maps of rings at two vertices that commute with the classes of constant maps and with the
evaluation give a semilinear map of homotopy groups, bijective when they are. -/
theorem exists_linearMap_homotopyGroup (n : ℕ) {m m' : SimplexCategoryᵒᵖ}
    {σ : (animatedAlgebras k).obj m} {τ : (animatedAlgebras k).obj m'}
    {i : Fin (m.unop.len + 1)} {j : Fin (m'.unop.len + 1)}
    (a : (piZeroChain τ).obj j ⟶ (piZeroChain σ).obj i)
    (b : (sphereClasses n τ).obj j ⟶ (sphereClasses n σ).obj i)
    (ha : Function.Bijective a.hom) (hb : Function.Bijective b.hom)
    (hc : ∀ r, b.hom (((sphereConstants n τ).app j).hom r) =
      ((sphereConstants n σ).app i).hom (a.hom r))
    (he : ∀ x, a.hom (((sphereEvaluation n τ).app j).hom x) =
      ((sphereEvaluation n σ).app i).hom (b.hom x)) :
    ∃ α : homotopyGroup n τ j →ₛₗ[a.hom.toRingHom] homotopyGroup n σ i,
      Function.Bijective α ∧ ∀ x, (α x).1 = b.hom x.1 := by
  let α : homotopyGroup n τ j →ₛₗ[a.hom.toRingHom] homotopyGroup n σ i :=
    { toFun := fun x => ⟨b.hom x.1, RingHom.mem_ker.2 <| (he x.1).symm.trans
        ((congrArg a.hom (RingHom.mem_ker.1 x.2)).trans (map_zero _))⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext ((map_mul _ _ _).trans (congrArg (· * _) (hc r))) }
  refine ⟨α, ⟨fun x y h => Subtype.ext (hb.1 (congrArg Subtype.val h)), fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := hb.2 y.1
  exact ⟨⟨x, RingHom.mem_ker.2 (ha.1 ((he x).trans ((congrArg _ hx).trans
    ((RingHom.mem_ker.1 y.2).trans (map_zero a.hom).symm))))⟩, Subtype.ext hx⟩

section Face

variable {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') {σ : (animatedAlgebras k).obj m}
  {v : (animatedAlgebras k).obj m'}

/-- The chain of `π₀` of a face is that of the simplex at the vertices of the face. -/
theorem piZeroChain_eq_of_map_eq (hv : (animatedAlgebras k).map θ σ = v) :
    piZeroChain v = θ.unop.toOrderHom.monotone.functor ⋙ piZeroChain σ := by
  subst hv
  exact congrArg (· ⋙ AlgebraPresheaf.toAlgebra k) (modelChain_map _ θ σ)

/-- The homotopy groups of a face map bijectively to those of the simplex, over the equality of
the chains of `π₀` and compatibly with the maps between vertices. -/
theorem exists_bijective_homotopyGroup_of_map_eq (n : ℕ)
    (hv : (animatedAlgebras k).map θ σ = v) :
    ∃ α : ∀ l, homotopyGroup n v l
        →ₛₗ[(pointHom (piZeroChain_eq_of_map_eq θ hv) l).hom.toRingHom]
          homotopyGroup n σ (θ.unop.toOrderHom.monotone.functor.obj l),
      (∀ l, Function.Bijective (α l)) ∧
        ∀ (l l' : Fin (m'.unop.len + 1)) (h : l ≤ l') (x : homotopyGroup n v l),
          α l' (homotopyGroupMap n v h x) =
            homotopyGroupMap n σ (θ.unop.toOrderHom.monotone h) (α l x) := by
  have hS : sphereClasses n v =
      θ.unop.toOrderHom.monotone.functor ⋙ sphereClasses n σ := by
    subst hv
    exact congrArg (· ⋙ AlgebraPresheaf.toAlgebra k) (modelChain_map _ θ σ)
  have hc : sphereConstants n v ≍
      Functor.whiskerLeft θ.unop.toOrderHom.monotone.functor (sphereConstants n σ) := by
    subst hv
    exact invariantAlgebraHom_map _ _ _ θ σ
  have he : sphereEvaluation n v ≍
      Functor.whiskerLeft θ.unop.toOrderHom.monotone.functor (sphereEvaluation n σ) := by
    subst hv
    exact invariantAlgebraHom_map _ _ _ θ σ
  obtain ⟨w, hw, hnat⟩ := exists_pointwise_of_heq (piZeroChain_eq_of_map_eq θ hv) hS hc he
  have h₁ : ∀ l, ∃ α : homotopyGroup n v l
        →ₛₗ[(pointHom (piZeroChain_eq_of_map_eq θ hv) l).hom.toRingHom]
          homotopyGroup n σ (θ.unop.toOrderHom.monotone.functor.obj l),
      Function.Bijective α ∧ ∀ x, (α x).1 = (w l).hom x.1 := fun l =>
    exists_linearMap_homotopyGroup n (pointHom (piZeroChain_eq_of_map_eq θ hv) l) (w l)
      (hw l).2.1 (hw l).1 (hw l).2.2.1 (hw l).2.2.2
  refine ⟨fun l => (h₁ l).choose, fun l => (h₁ l).choose_spec.1, fun l l' h x => Subtype.ext ?_⟩
  exact ((h₁ l').choose_spec.2 _).trans ((hnat l l' (homOfLE h) x.1).trans
    (congrArg _ ((h₁ l).choose_spec.2 x).symm))

end Face

/-- A map of homotopy groups is a base change when, seen at the vertices of simplices whose last
sides are base changes and together identify `π₀` with a product, it becomes a base change. -/
private theorem isSemilinearBaseChange_homotopyGroupMap_of_maps (q : ℕ) {ι : Type} [Fintype ι]
    {m m' : SimplexCategoryᵒᵖ} {v : (animatedAlgebras k).obj m'}
    {i₀ i₁ : Fin (m'.unop.len + 1)} (h : i₀ ≤ i₁) {σ : ι → (animatedAlgebras k).obj m}
    {j₀ j₁ j₂ : Fin (m.unop.len + 1)} (h₀₁ : j₀ ≤ j₁) (h₁₂ : j₁ ≤ j₂)
    {a₀ : ∀ i, (piZeroChain v).obj i₀ ⟶ (piZeroChain (σ i)).obj j₀}
    {a₁ : ∀ i, (piZeroChain v).obj i₁ ⟶ (piZeroChain (σ i)).obj j₁}
    (α₀ : ∀ i, homotopyGroup q v i₀ →ₛₗ[(a₀ i).hom.toRingHom] homotopyGroup q (σ i) j₀)
    (α₁ : ∀ i, homotopyGroup q v i₁ →ₛₗ[(a₁ i).hom.toRingHom] homotopyGroup q (σ i) j₁)
    (ha₀ : ∀ i, Function.Bijective (a₀ i).hom) (ha₁ : ∀ i, Function.Bijective (a₁ i).hom)
    (hα₀ : ∀ i, Function.Bijective (α₀ i)) (hα₁ : ∀ i, Function.Bijective (α₁ i))
    (hnat : ∀ i x, α₁ i (homotopyGroupMap q v h x) = homotopyGroupMap q (σ i) h₀₁ (α₀ i x))
    (hnat₀ : ∀ i r, (a₁ i).hom (((piZeroChain v).map (homOfLE h)).hom r) =
      ((piZeroChain (σ i)).map (homOfLE h₀₁)).hom ((a₀ i).hom r))
    (hρ : Function.Bijective fun r i =>
      ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom ((a₁ i).hom r))
    (hl : ∀ i, (homotopyGroupMap q (σ i) h₁₂).IsSemilinearBaseChange)
    (hc : ∀ i, (homotopyGroupMap q (σ i) (h₀₁.trans h₁₂)).IsSemilinearBaseChange) :
    (homotopyGroupMap q v h).IsSemilinearBaseChange := by
  let ρ := fun i => ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom.comp (a₁ i).hom.toRingHom
  let φ := fun i =>
    ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom.toRingHom.comp (a₀ i).hom.toRingHom
  have t₁ : ∀ i, RingHomCompTriple (a₁ i).hom.toRingHom
      ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom (ρ i) := fun _ => ⟨rfl⟩
  have t₀ : ∀ i, RingHomCompTriple (a₀ i).hom.toRingHom
      ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom.toRingHom (φ i) := fun _ => ⟨rfl⟩
  let qm : ∀ i, homotopyGroup q v i₁ →ₛₗ[ρ i] homotopyGroup q (σ i) j₂ :=
    fun i => (homotopyGroupMap q (σ i) h₁₂).comp (α₁ i)
  let fm : ∀ i, homotopyGroup q v i₀ →ₛₗ[φ i] homotopyGroup q (σ i) j₂ :=
    fun i => (homotopyGroupMap q (σ i) (h₀₁.trans h₁₂)).comp (α₀ i)
  have hqm : ∀ i, (qm i).IsSemilinearBaseChange := fun i =>
    (LinearMap.IsSemilinearBaseChange.of_bijective (g := α₁ i) (ha₁ i) (hα₁ i)).comp (hl i)
  have hfm : ∀ i, (fm i).IsSemilinearBaseChange := fun i =>
    (LinearMap.IsSemilinearBaseChange.of_bijective (g := α₀ i) (ha₀ i) (hα₀ i)).comp (hc i)
  have hcr : ∀ i r, ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom
        ((a₁ i).hom (((piZeroChain v).map (homOfLE h)).hom r)) =
      ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom ((a₀ i).hom r) := fun i r => by
    rw [hnat₀ i r]
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      ((piZeroChain (σ i)).map_comp (homOfLE h₀₁) (homOfLE h₁₂))) ((a₀ i).hom r)).symm
  refine LinearMap.isSemilinearBaseChange_of_bijective_pi_of_comp (ρ := ρ) (φ := φ) hρ hcr
    (homotopyGroupMap q v h) qm (LinearMap.bijective_pi_of_isSemilinearBaseChange hρ hqm) fm hfm
    fun i x => ?_
  refine (congrArg (homotopyGroupMap q (σ i) h₁₂) (hnat i x)).trans
    (Subtype.ext ?_)
  exact (congrArg (fun F : (sphereClasses q (σ i)).obj j₀ ⟶
      (sphereClasses q (σ i)).obj j₂ =>
    F.hom (α₀ i x).1) ((sphereClasses q (σ i)).map_comp (homOfLE h₀₁) (homOfLE h₁₂))).symm

/-- A map of homotopy groups of a common face of simplices is a base change when their last sides
are base changes that together identify `π₀` with a product and their long sides are base
changes. -/
theorem isSemilinearBaseChange_homotopyGroupMap_of_factors (q : ℕ) {ι : Type} [Fintype ι]
    {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') {v : (animatedAlgebras k).obj m'}
    {σ : ι → (animatedAlgebras k).obj m} (hv : ∀ i, (animatedAlgebras k).map θ (σ i) = v)
    {i₀ i₁ : Fin (m'.unop.len + 1)} (h : i₀ ≤ i₁) {j₂ : Fin (m.unop.len + 1)}
    (h₁₂ : θ.unop.toOrderHom.monotone.functor.obj i₁ ≤ j₂)
    (hρ : Function.Bijective fun r i => ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom
      ((pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₁).hom r))
    (hl : ∀ i, (homotopyGroupMap q (σ i) h₁₂).IsSemilinearBaseChange)
    (hc : ∀ i, (homotopyGroupMap q (σ i)
      (le_trans (θ.unop.toOrderHom.monotone h) h₁₂)).IsSemilinearBaseChange) :
    (homotopyGroupMap q v h).IsSemilinearBaseChange := by
  have hα := fun i => exists_bijective_homotopyGroup_of_map_eq θ q (hv i)
  have h₀₁ : θ.unop.toOrderHom.monotone.functor.obj i₀ ≤
      θ.unop.toOrderHom.monotone.functor.obj i₁ := θ.unop.toOrderHom.monotone h
  have hnat₀ : ∀ i r, (pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₁).hom
      (((piZeroChain v).map (homOfLE h)).hom r) =
      ((piZeroChain (σ i)).map (homOfLE h₀₁)).hom
        ((pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₀).hom r) := fun i r => by
    have e := congrArg CommAlgCat.Hom.hom (pointHom_naturality
      (piZeroChain_eq_of_map_eq θ (hv i)) (homOfLE h) (homOfLE h₀₁))
    rw [CommAlgCat.hom_comp, CommAlgCat.hom_comp] at e
    exact DFunLike.congr_fun e r
  exact isSemilinearBaseChange_homotopyGroupMap_of_maps q h h₀₁ h₁₂
    (fun i => (hα i).choose i₀) (fun i => (hα i).choose i₁)
    (fun i => bijective_pointHom _ _) (fun i => bijective_pointHom _ _)
    (fun i => (hα i).choose_spec.1 _) (fun i => (hα i).choose_spec.1 _)
    (fun i => (hα i).choose_spec.2 i₀ i₁ h) hnat₀ hρ hl hc

/-- A map of `π₀` of a common face of simplices is flat and smooth, and flat on homotopy groups,
when their last sides are flat and together identify `π₀` with a product and their long sides are
smooth. -/
theorem isSmooth_of_factors {ι : Type} [Fintype ι] {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    {v : (animatedAlgebras k).obj m'} {σ : ι → (animatedAlgebras k).obj m}
    (hv : ∀ i, (animatedAlgebras k).map θ (σ i) = v) {i₀ i₁ : Fin (m'.unop.len + 1)} (h : i₀ ≤ i₁)
    {j₂ : Fin (m.unop.len + 1)} (h₁₂ : θ.unop.toOrderHom.monotone.functor.obj i₁ ≤ j₂)
    (hρ : Function.Bijective fun r i => ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom
      ((pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₁).hom r))
    (hl : ∀ i, ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom.Flat ∧
      ∀ q, (homotopyGroupMap q (σ i) h₁₂).IsSemilinearBaseChange)
    (hc : ∀ i, (((piZeroChain (σ i)).map
        (homOfLE (le_trans (θ.unop.toOrderHom.monotone h) h₁₂))).hom.toRingHom.Flat ∧
      ∀ q, (homotopyGroupMap q (σ i)
        (le_trans (θ.unop.toOrderHom.monotone h) h₁₂)).IsSemilinearBaseChange) ∧
      ((piZeroChain (σ i)).map
        (homOfLE (le_trans (θ.unop.toOrderHom.monotone h) h₁₂))).hom.toRingHom.Smooth) :
    (((piZeroChain v).map (homOfLE h)).hom.toRingHom.Flat ∧
      ∀ q, (homotopyGroupMap q v h).IsSemilinearBaseChange) ∧
      ((piZeroChain v).map (homOfLE h)).hom.toRingHom.Smooth := by
  have h₀₁ : θ.unop.toOrderHom.monotone.functor.obj i₀ ≤
      θ.unop.toOrderHom.monotone.functor.obj i₁ := θ.unop.toOrderHom.monotone h
  let a₀ := fun i => pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₀
  let ρ := fun i => ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom.toRingHom.comp
    (pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₁).hom.toRingHom
  let φ := fun i => ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom.toRingHom.comp
    (a₀ i).hom.toRingHom
  have hcr : ∀ i r, ρ i (((piZeroChain v).map (homOfLE h)).hom r) = φ i r := fun i r => by
    have e := congrArg CommAlgCat.Hom.hom (pointHom_naturality
      (piZeroChain_eq_of_map_eq θ (hv i)) (homOfLE h) (homOfLE h₀₁))
    rw [CommAlgCat.hom_comp, CommAlgCat.hom_comp] at e
    show ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom
        ((pointHom (piZeroChain_eq_of_map_eq θ (hv i)) i₁).hom
          (((piZeroChain v).map (homOfLE h)).hom r)) =
      ((piZeroChain (σ i)).map (homOfLE (h₀₁.trans h₁₂))).hom ((a₀ i).hom r)
    exact (congrArg ((piZeroChain (σ i)).map (homOfLE h₁₂)).hom (DFunLike.congr_fun e r)).trans
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
        ((piZeroChain (σ i)).map_comp (homOfLE h₀₁) (homOfLE h₁₂))) ((a₀ i).hom r)).symm
  have hb : ∀ i, Function.Bijective (a₀ i).hom.toRingHom := fun i => bijective_pointHom _ _
  exact ⟨⟨RingHom.flat_of_bijective_pi_of_comp (ρ := ρ) (φ := φ) hρ hcr fun i =>
      RingHom.Flat.comp (RingHom.Flat.of_bijective (hb i)) (hc i).1.1,
    fun q => isSemilinearBaseChange_homotopyGroupMap_of_factors q θ hv h h₁₂ hρ
      (fun i => (hl i).2 q) fun i => (hc i).1.2 q⟩,
    RingHom.smooth_of_bijective_pi_of_comp (ρ := ρ) (φ := φ) hρ hcr fun i =>
      (RingHom.Smooth.of_bijective (hb i)).comp (hc i).2⟩

/-- In a triangle, the last side seen at the vertices of the first one is, up to equalities of
objects, the map of `π₀` of the last side. -/
theorem exists_pointHom_comp_eq {x y z : (animatedAlgebras k) _⦋0⦌} {g : SSet.Edge x y}
    {l : SSet.Edge y z} {c : SSet.Edge x z} (s : SSet.Edge.CompStruct g l c) :
    ∃ (A : (piZeroChain (m := op ⦋1⦌) g.edge).obj (1 : Fin 2) = nerveEquiv ((piZero k).app _ y))
      (B : nerveEquiv ((piZero k).app _ z) = (piZeroChain s.simplex).obj (2 : Fin 3)),
      pointHom (piZeroChain_eq_of_map_eq (v := (g.edge : (animatedAlgebras k).obj (op ⦋1⦌)))
          (SimplexCategory.δ 2).op s.d₂) (1 : Fin 2) ≫
        (piZeroChain s.simplex).map (homOfLE (Fin.le_last (1 : Fin 3))) =
      eqToHom A ≫ nerve.homEquiv (l.map (piZero k)) ≫ eqToHom B := by
  have h₀ := piZeroChain_eq_of_map_eq (v := (l.edge : (animatedAlgebras k).obj (op ⦋1⦌)))
    (SimplexCategory.δ 0).op s.d₀
  exact ⟨congrArg nerveEquiv (g.map (piZero k)).tgt_eq,
    (congrArg nerveEquiv (l.map (piZero k)).tgt_eq).symm.trans
      (Functor.congr_obj h₀ (1 : Fin 2)),
    eqToHom_app_comp_map _ (l.map (piZero k)) h₀ rfl _ _ _⟩

set_option maxHeartbeats 800000 in
/-- **Smoothness is tested on the factors of a product.**  A map is smooth when its composites
with flat maps that together identify `π₀` of its target with a product are smooth. -/
theorem IsSmooth.of_bijective_pi {n : ℕ} {x y : (animatedAlgebras k) _⦋0⦌}
    {z : Fin n → (animatedAlgebras k) _⦋0⦌} {g : SSet.Edge x y} {l : ∀ i, SSet.Edge y (z i)}
    {c : ∀ i, SSet.Edge x (z i)} (s : ∀ i, SSet.Edge.CompStruct g (l i) (c i))
    (hl : ∀ i, IsFlat (l i).edge)
    (hρ : Function.Bijective fun r i => (nerve.homEquiv ((l i).map (piZero k))).hom r)
    (hc : ∀ i, IsSmooth (c i).edge) : IsSmooth g.edge := by
  choose A B hAB using fun i => exists_pointHom_comp_eq (s i)
  let e : (piZeroChain (m := op ⦋1⦌) g.edge).obj (1 : Fin 2) = nerveEquiv ((piZero k).app _ y) :=
    congrArg nerveEquiv (g.map (piZero k)).tgt_eq
  have h₁ := (Function.Bijective.piMap fun i =>
    ConcreteCategory.bijective_of_isIso (eqToHom (B i))).comp
      (hρ.comp (ConcreteCategory.bijective_of_isIso (eqToHom e)))
  refine isSmooth_of_factors (v := (g.edge : (animatedAlgebras k).obj (op ⦋1⦌)))
    (SimplexCategory.δ 2).op (fun i => (s i).d₂) (Fin.zero_le (1 : Fin 2)) (j₂ := (2 : Fin 3))
    (Fin.le_last _) ?_ (fun i => ?_) fun i => ?_
  · exact (congrArg Function.Bijective (funext fun r => funext fun i =>
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hAB i)) r)).mpr h₁
  · exact (isFlat_map_iff (s i).simplex (SimplexCategory.δ 0).op (i := (1 : Fin 3)) (j := 2) rfl
      rfl (Fin.le_last _)).1 ((congrArg IsFlat (s i).d₀).mpr (hl i))
  · exact (isSmooth_map_iff (s i).simplex (SimplexCategory.δ 1).op (i := (0 : Fin 3)) (j := 2) rfl
      rfl (Fin.zero_le _)).1 ((congrArg IsSmooth (s i).d₁).mpr (hc i))

end DerivedGeometry.animatedAlgebras

end
