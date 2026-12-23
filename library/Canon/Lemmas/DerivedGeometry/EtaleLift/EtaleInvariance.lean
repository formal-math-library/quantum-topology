import Canon.DerivedGeometry.Etale
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.EtaleLift.BaseChangeLocal
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Invertible maps are étale and étale maps compose

The homotopy groups of a face of a simplex of animated algebras are those of the simplex at the
vertices of the face.  It follows that flat and étale maps compose along `2`-simplices, that
invertible maps are étale, and that being étale is invariant under invertible maps in the
homotopy category.

## Main results

* `DerivedGeometry.animatedAlgebras.IsFlat.comp`, `IsEtale.comp`: composition.
* `DerivedGeometry.animatedAlgebras.isEtale_of_isInvertibleEdge`.
* `DerivedGeometry.animatedAlgebras.IsEtale.of_homMk_eq`: invariance.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

section Transport

variable {k : Type u} [CommRing k]

/-- Transformations of equal functors with equal components are equal. -/
theorem heq_natTrans {J E : Type*} [Category J] [Category E] {F F' G G' : J ⥤ E} (hF : F = F')
    (hG : G = G') {α : F ⟶ G} {β : F' ⟶ G'} (h : ∀ j, α.app j ≍ β.app j) : α ≍ β := by
  subst hF hG
  exact heq_of_eq (NatTrans.ext (funext fun j => eq_of_heq (h j)))

/-- Transformations of equal functors into a full subcategory with equal underlying components
are equal, also after composing with a functor. -/
theorem heq_whiskerRight_comp {J J' E E' : Type*} [Category J] [Category J'] [Category E]
    [Category E'] {P : ObjectProperty E} (T : P.FullSubcategory ⥤ E') (w : J ⥤ J')
    {F G : J ⥤ P.FullSubcategory} {F' G' : J' ⥤ P.FullSubcategory} (hF : F = w ⋙ F')
    (hG : G = w ⋙ G') {α : F ⟶ G} {β : F' ⟶ G'}
    (h : ∀ j, (α.app j).hom ≍ (β.app (w.obj j)).hom) :
    Functor.whiskerRight α T ≍ Functor.whiskerLeft w (Functor.whiskerRight β T) := by
  subst hF hG
  exact heq_of_eq (NatTrans.ext (funext fun j =>
    congrArg T.map (ObjectProperty.hom_ext _ (eq_of_heq (h j)))))

variable {P Q : Kan.{u} ⥤ Type u} (hP : IsProductInvariant P) (hQ : IsProductInvariant Q)

/-- The chain of algebras of invariants of a face or degeneracy is the restricted chain. -/
theorem modelChain_map_comp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : (animatedAlgebras k).obj n) :
    modelChain hP ((animatedAlgebras k).map θ σ) ⋙ AlgebraPresheaf.toAlgebra k =
      θ.unop.toOrderHom.monotone.functor ⋙ modelChain hP σ ⋙ AlgebraPresheaf.toAlgebra k :=
  (congrArg (fun F => F ⋙ AlgebraPresheaf.toAlgebra k) (modelChain_map hP θ σ)).trans
    (Functor.assoc _ _ _)

/-- The maps of algebras of invariants of a face or degeneracy are the restricted maps. -/
theorem invariantAlgebraHom_map (η : P ⟶ Q) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : (animatedAlgebras k).obj n) :
    invariantAlgebraHom hP hQ η ((animatedAlgebras k).map θ σ) ≍
      Functor.whiskerLeft (θ.unop.toOrderHom.monotone.functor)
        (invariantAlgebraHom hP hQ η σ) := by
  unfold invariantAlgebraHom
  refine heq_whiskerRight_comp (AlgebraPresheaf.toAlgebra k) _ (modelChain_map hP θ σ)
    (modelChain_map hQ θ σ) fun i => ?_
  refine heq_natTrans (congrArg (·.obj i) (valuesChain_map hP θ σ))
    (congrArg (·.obj i) (valuesChain_map hQ θ σ)) fun a => ?_
  exact congr_arg_heq η.app
      (rfl : kanObj (simplexValues ((animatedAlgebras k).map θ σ)) (i, a) =
        kanObj (simplexValues σ) (θ.unop.toOrderHom i, a))

end Transport

namespace animatedAlgebras

variable {k : Type u} [CommRing k]

/-- Equal diagrams with equal maps between them are isomorphic, compatibly with the maps. -/
theorem exists_iso_whiskerLeft {J J' E : Type*} [Category J] [Category J'] [Category E]
    {C' S' : J' ⥤ E} {C S : J ⥤ E} {θ : J' ⥤ J} (hC : C' = θ ⋙ C) (hS : S' = θ ⋙ S)
    {c' : C' ⟶ S'} {e' : S' ⟶ C'} {c : C ⟶ S} {e : S ⟶ C}
    (hc : c' ≍ Functor.whiskerLeft θ c) (he : e' ≍ Functor.whiskerLeft θ e) :
    ∃ (a : C' ≅ θ ⋙ C) (b : S' ≅ θ ⋙ S), c' ≫ b.hom = a.hom ≫ Functor.whiskerLeft θ c ∧
      e' ≫ a.hom = b.hom ≫ Functor.whiskerLeft θ e := by
  subst hC hS
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq he
  exact ⟨Iso.refl _, Iso.refl _, by simp, by simp⟩

/-- A base change of homotopy groups between two vertices passes to isomorphic ones. -/
theorem isSemilinearBaseChange_homotopyGroupMap_of_iso (n : ℕ) {m m' : SimplexCategoryᵒᵖ}
    {σ : (animatedAlgebras k).obj m} {τ : (animatedAlgebras k).obj m'}
    {i j : Fin (m.unop.len + 1)} {i' j' : Fin (m'.unop.len + 1)} (h : i ≤ j) (h' : i' ≤ j')
    (a : (piZeroChain τ).obj i' ≅ (piZeroChain σ).obj i)
    (b : (piZeroChain σ).obj j ≅ (piZeroChain τ).obj j')
    (a' : (sphereClasses n τ).obj i' ≅ (sphereClasses n σ).obj i)
    (b' : (sphereClasses n σ).obj j ≅ (sphereClasses n τ).obj j')
    (hmap : (piZeroChain τ).map (homOfLE h') = a.hom ≫ (piZeroChain σ).map (homOfLE h) ≫ b.hom)
    (hmap' : (sphereClasses n τ).map (homOfLE h') =
      a'.hom ≫ (sphereClasses n σ).map (homOfLE h) ≫ b'.hom)
    (hc : (sphereConstants n τ).app i' ≫ a'.hom = a.hom ≫ (sphereConstants n σ).app i)
    (hd : (sphereConstants n σ).app j ≫ b'.hom = b.hom ≫ (sphereConstants n τ).app j')
    (he : (sphereEvaluation n τ).app i' ≫ a.hom = a'.hom ≫ (sphereEvaluation n σ).app i)
    (hf : (sphereEvaluation n σ).app j ≫ b.hom = b'.hom ≫ (sphereEvaluation n τ).app j')
    (hg : (homotopyGroupMap n σ h).IsSemilinearBaseChange) :
    (homotopyGroupMap n τ h').IsSemilinearBaseChange := by
  let α : homotopyGroup n τ i' →ₛₗ[a.hom.hom.toRingHom] homotopyGroup n σ i :=
    { toFun := fun x => ⟨a'.hom.hom x.1, RingHom.mem_ker.2 <|
        (congrArg (·.hom x.1) he).symm.trans
          ((congrArg a.hom.hom (RingHom.mem_ker.1 x.2)).trans (map_zero _))⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext ((map_mul _ _ _).trans
        (congrArg (· * _) (congrArg (·.hom r) hc))) }
  let β : homotopyGroup n σ j →ₛₗ[b.hom.hom.toRingHom] homotopyGroup n τ j' :=
    { toFun := fun x => ⟨b'.hom.hom x.1, RingHom.mem_ker.2 <|
        (congrArg (·.hom x.1) hf).symm.trans
          ((congrArg b.hom.hom (RingHom.mem_ker.1 x.2)).trans (map_zero _))⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext ((map_mul _ _ _).trans
        (congrArg (· * _) (congrArg (·.hom r) hd))) }
  have hα : Function.Bijective α :=
    ⟨fun x y hxy => Subtype.ext ((ConcreteCategory.bijective_of_isIso a'.hom).1
      (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso a'.hom).2 y.1
      refine ⟨⟨x, RingHom.mem_ker.2 ((ConcreteCategory.bijective_of_isIso a.hom).1 ?_)⟩,
        Subtype.ext hx⟩
      exact ((congrArg (·.hom x) he).trans ((congrArg _ hx).trans (RingHom.mem_ker.1 y.2))).trans
        (map_zero a.hom.hom).symm⟩
  have hβ : Function.Bijective β :=
    ⟨fun x y hxy => Subtype.ext ((ConcreteCategory.bijective_of_isIso b'.hom).1
      (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso b'.hom).2 y.1
      refine ⟨⟨x, RingHom.mem_ker.2 ((ConcreteCategory.bijective_of_isIso b.hom).1 ?_)⟩,
        Subtype.ext hx⟩
      exact ((congrArg (·.hom x) hf).trans ((congrArg _ hx).trans (RingHom.mem_ker.1 y.2))).trans
        (map_zero b.hom.hom).symm⟩
  have : RingHomCompTriple a.hom.hom.toRingHom ((piZeroChain σ).map (homOfLE h)).hom.toRingHom
      (((piZeroChain σ).map (homOfLE h)).hom.toRingHom.comp a.hom.hom.toRingHom) := ⟨rfl⟩
  have : RingHomCompTriple (((piZeroChain σ).map (homOfLE h)).hom.toRingHom.comp
      a.hom.hom.toRingHom) b.hom.hom.toRingHom
      ((piZeroChain τ).map (homOfLE h')).hom.toRingHom :=
    ⟨(congrArg (·.hom.toRingHom) hmap).symm⟩
  have key := ((LinearMap.IsSemilinearBaseChange.of_bijective (g := α)
    (ConcreteCategory.bijective_of_isIso a.hom) hα).comp hg).comp
      (LinearMap.IsSemilinearBaseChange.of_bijective (g := β)
        (ConcreteCategory.bijective_of_isIso b.hom) hβ)
      (χ := ((piZeroChain τ).map (homOfLE h')).hom.toRingHom)
  rwa [show homotopyGroupMap n τ h' = β.comp ((homotopyGroupMap n σ h).comp α) from
    LinearMap.ext fun x => Subtype.ext (congrArg (·.hom x.1) hmap')]

variable {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)

/-- The homotopy groups of a face are those of the simplex at the vertices of the face. -/
theorem exists_iso_map (n : ℕ) :
    ∃ (a : piZeroChain ((animatedAlgebras k).map θ σ) ≅
        θ.unop.toOrderHom.monotone.functor ⋙ piZeroChain σ)
      (b : sphereClasses n ((animatedAlgebras k).map θ σ) ≅
        θ.unop.toOrderHom.monotone.functor ⋙ sphereClasses n σ),
      sphereConstants n ((animatedAlgebras k).map θ σ) ≫ b.hom =
          a.hom ≫ Functor.whiskerLeft _ (sphereConstants n σ) ∧
        sphereEvaluation n ((animatedAlgebras k).map θ σ) ≫ a.hom =
          b.hom ≫ Functor.whiskerLeft _ (sphereEvaluation n σ) :=
  exists_iso_whiskerLeft (θ := θ.unop.toOrderHom.monotone.functor) (C := piZeroChain σ)
    (S := sphereClasses n σ) (modelChain_map_comp _ θ σ) (modelChain_map_comp _ θ σ)
    (invariantAlgebraHom_map _ _ _ θ σ) (invariantAlgebraHom_map _ _ _ θ σ)

/-- The map of `π₀` of a face is, up to isomorphisms, that of the simplex. -/
theorem piZeroMap_map_iff {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {i j : Fin (m'.unop.len + 1)} (h : i ≤ j)
    {i' j' : Fin (m.unop.len + 1)} (hi : θ.unop.toOrderHom i = i') (hj : θ.unop.toOrderHom j = j')
    (h' : i' ≤ j') :
    P ((piZeroChain ((animatedAlgebras k).map θ σ)).map (homOfLE h)).hom.toRingHom ↔
      P ((piZeroChain σ).map (homOfLE h')).hom.toRingHom := by
  subst hi hj
  obtain ⟨a, -, -, -⟩ := exists_iso_map θ σ 0
  let e := fun l => (CommAlgCat.algEquivOfIso (a.app l)).toRingEquiv
  have hn : ∀ x, (a.hom.app j).hom
      (((piZeroChain ((animatedAlgebras k).map θ σ)).map (homOfLE h)).hom x) =
      ((piZeroChain σ).map (homOfLE h')).hom ((a.hom.app i).hom x) :=
    fun x => congrArg (·.hom x) (a.hom.naturality (homOfLE h))
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ (e j) (hP.2 _ (e i).symm hf))
    show (a.hom.app j).hom (((piZeroChain ((animatedAlgebras k).map θ σ)).map (homOfLE h)).hom
      ((e i).symm x)) = _
    rw [hn]
    exact congrArg _ ((e i).apply_symm_apply x)
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ (e j).symm (hP.2 _ (e i) hf))
    show (e j).symm (((piZeroChain σ).map (homOfLE h')).hom ((a.hom.app i).hom x)) = _
    rw [← hn]
    exact (e j).symm_apply_apply _

/-- Base change of homotopy groups along a face is base change along the simplex. -/
theorem isSemilinearBaseChange_homotopyGroupMap_map_iff (n : ℕ)
    {i j : Fin (m'.unop.len + 1)} (h : i ≤ j) {i' j' : Fin (m.unop.len + 1)}
    (hi : θ.unop.toOrderHom i = i') (hj : θ.unop.toOrderHom j = j') (h' : i' ≤ j') :
    (homotopyGroupMap n ((animatedAlgebras k).map θ σ) h).IsSemilinearBaseChange ↔
      (homotopyGroupMap n σ h').IsSemilinearBaseChange := by
  subst hi hj
  obtain ⟨a, b, hc, he⟩ := exists_iso_map θ σ n
  have hc' := fun l => congrArg (fun t => t.app l) hc
  have he' := fun l => congrArg (fun t => t.app l) he
  have na : (piZeroChain ((animatedAlgebras k).map θ σ)).map (homOfLE h) ≫ (a.app j).hom =
      (a.app i).hom ≫ (piZeroChain σ).map (homOfLE h') := a.hom.naturality (homOfLE h)
  have nb : (sphereClasses n ((animatedAlgebras k).map θ σ)).map (homOfLE h) ≫ (b.app j).hom =
      (b.app i).hom ≫ (sphereClasses n σ).map (homOfLE h') := b.hom.naturality (homOfLE h)
  refine ⟨fun hg => isSemilinearBaseChange_homotopyGroupMap_of_iso n h h' (a.app i).symm (a.app j)
      (b.app i).symm (b.app j) ((Iso.eq_inv_comp (a.app i)).2 na.symm)
      ((Iso.eq_inv_comp (b.app i)).2 nb.symm) ?_ (hc' j) ?_ (he' j) hg,
    fun hg => isSemilinearBaseChange_homotopyGroupMap_of_iso n h' h (a.app i) (a.app j).symm
      (b.app i) (b.app j).symm (((Iso.eq_comp_inv (a.app j)).2 na).trans (Category.assoc _ _ _))
      (((Iso.eq_comp_inv (b.app j)).2 nb).trans (Category.assoc _ _ _)) (hc' i) ?_ (he' i) ?_ hg⟩
  · exact (Iso.comp_inv_eq (b.app i)).2
      ((((Iso.inv_comp_eq (a.app i)).2 (hc' i)).symm).trans (Category.assoc _ _ _).symm)
  · exact (Iso.comp_inv_eq (a.app i)).2
      ((((Iso.inv_comp_eq (b.app i)).2 (he' i)).symm).trans (Category.assoc _ _ _).symm)
  · exact (Iso.comp_inv_eq (b.app j)).2
      ((((Iso.inv_comp_eq (a.app j)).2 (hc' j)).symm).trans (Category.assoc _ _ _).symm)
  · exact (Iso.comp_inv_eq (a.app j)).2
      ((((Iso.inv_comp_eq (b.app j)).2 (he' j)).symm).trans (Category.assoc _ _ _).symm)

/-- An edge of a simplex is flat exactly when the simplex is so between its two vertices. -/
theorem isFlat_map_iff (θ : m ⟶ op ⦋1⦌) {i j : Fin (m.unop.len + 1)}
    (hi : θ.unop.toOrderHom (0 : Fin 2) = i) (hj : θ.unop.toOrderHom (1 : Fin 2) = j)
    (h : i ≤ j) : IsFlat ((animatedAlgebras k).map θ σ) ↔
      ((piZeroChain σ).map (homOfLE h)).hom.toRingHom.Flat ∧
        ∀ n, (homotopyGroupMap n σ h).IsSemilinearBaseChange :=
  and_congr (piZeroMap_map_iff θ σ RingHom.Flat.respectsIso _ hi hj h)
    (forall_congr' fun n => isSemilinearBaseChange_homotopyGroupMap_map_iff θ σ n _ hi hj h)

/-- An edge of a simplex is étale exactly when the simplex is so between its two vertices. -/
theorem isEtale_map_iff (θ : m ⟶ op ⦋1⦌) {i j : Fin (m.unop.len + 1)}
    (hi : θ.unop.toOrderHom (0 : Fin 2) = i) (hj : θ.unop.toOrderHom (1 : Fin 2) = j)
    (h : i ≤ j) : IsEtale ((animatedAlgebras k).map θ σ) ↔
      (((piZeroChain σ).map (homOfLE h)).hom.toRingHom.Flat ∧
        ∀ n, (homotopyGroupMap n σ h).IsSemilinearBaseChange) ∧
        ((piZeroChain σ).map (homOfLE h)).hom.toRingHom.Etale :=
  and_congr (isFlat_map_iff σ θ hi hj h)
    (piZeroMap_map_iff θ σ RingHom.Etale.respectsIso _ hi hj h)

/-- Flatness along a simplex composes. -/
theorem flat_trans {i j l : Fin (m.unop.len + 1)} {h : i ≤ j} {h' : j ≤ l}
    (hf : ((piZeroChain σ).map (homOfLE h)).hom.toRingHom.Flat ∧
      ∀ n, (homotopyGroupMap n σ h).IsSemilinearBaseChange)
    (hg : ((piZeroChain σ).map (homOfLE h')).hom.toRingHom.Flat ∧
      ∀ n, (homotopyGroupMap n σ h').IsSemilinearBaseChange) :
    ((piZeroChain σ).map (homOfLE (h.trans h'))).hom.toRingHom.Flat ∧
      ∀ n, (homotopyGroupMap n σ (h.trans h')).IsSemilinearBaseChange := by
  have hcomp := (piZeroChain σ).map_comp (homOfLE h) (homOfLE h')
  refine ⟨(congrArg (fun t => t.hom.toRingHom.Flat) hcomp).mpr (RingHom.Flat.comp hf.1 hg.1),
    fun n => ?_⟩
  have : RingHomCompTriple ((piZeroChain σ).map (homOfLE h)).hom.toRingHom
      ((piZeroChain σ).map (homOfLE h')).hom.toRingHom
      ((piZeroChain σ).map (homOfLE (h.trans h'))).hom.toRingHom :=
    ⟨(congrArg (·.hom.toRingHom) hcomp).symm⟩
  have e : homotopyGroupMap n σ (h.trans h') =
      (homotopyGroupMap n σ h').comp (homotopyGroupMap n σ h) :=
    LinearMap.ext fun t => Subtype.ext
      (congrArg (·.hom t.1) ((sphereClasses n σ).map_comp (homOfLE h) (homOfLE h')))
  rw [e]
  exact (hf.2 n).comp (hg.2 n)

section Composition

variable {x y z : (animatedAlgebras k) _⦋0⦌} {e₀₁ : SSet.Edge x y} {e₁₂ : SSet.Edge y z}
  {e₀₂ : SSet.Edge x z}

/-- **Flat maps compose.** -/
theorem IsFlat.comp (s : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀₁ : IsFlat e₀₁.edge)
    (h₁₂ : IsFlat e₁₂.edge) : IsFlat e₀₂.edge := by
  rw [← s.d₂] at h₀₁
  rw [← s.d₀] at h₁₂
  rw [← s.d₁]
  exact (isFlat_map_iff s.simplex (SimplexCategory.δ 1).op (i := (0 : Fin 3)) (j := 2) rfl rfl
    (Fin.zero_le _)).2 (flat_trans s.simplex
      ((isFlat_map_iff s.simplex (SimplexCategory.δ 2).op (i := (0 : Fin 3)) (j := 1) rfl rfl
        (Fin.zero_le _)).1 h₀₁)
      ((isFlat_map_iff s.simplex (SimplexCategory.δ 0).op (i := (1 : Fin 3)) (j := 2) rfl rfl
        (Fin.le_last _)).1 h₁₂))

/-- **Étale maps compose.** -/
theorem IsEtale.comp (s : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀₁ : IsEtale e₀₁.edge)
    (h₁₂ : IsEtale e₁₂.edge) : IsEtale e₀₂.edge := by
  rw [← s.d₂] at h₀₁
  rw [← s.d₀] at h₁₂
  rw [← s.d₁]
  have h₁ := (isEtale_map_iff s.simplex (SimplexCategory.δ 2).op (i := (0 : Fin 3)) (j := 1)
    rfl rfl (Fin.zero_le _)).1 h₀₁
  have h₂ := (isEtale_map_iff s.simplex (SimplexCategory.δ 0).op (i := (1 : Fin 3)) (j := 2)
    rfl rfl (Fin.le_last _)).1 h₁₂
  refine (isEtale_map_iff s.simplex (SimplexCategory.δ 1).op (i := (0 : Fin 3)) (j := 2) rfl rfl
    (Fin.zero_le _)).2 ⟨flat_trans s.simplex h₁.1 h₂.1, ?_⟩
  have hcomp := (piZeroChain s.simplex).map_comp (homOfLE (Fin.zero_le (1 : Fin 3)))
    (homOfLE (Fin.le_last (1 : Fin 3)))
  exact (congrArg (fun t => t.hom.toRingHom.Etale) hcomp).mpr
    (RingHom.Etale.stableUnderComposition _ _ h₁.2 h₂.2)

end Composition

/-- **An invertible map is étale.** -/
theorem isEtale_of_isInvertibleEdge {x y : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge x y)
    (he : InfinityCat.IsInvertibleEdge e) : IsEtale e.edge := by
  have hP : IsIso ((piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    isIso_map'_of_isInvertibleEdge (e.map (piZero k)) (he.map _)
  have hb : Function.Bijective (piZeroMap e.edge) := ConcreteCategory.bijective_of_isIso
    ((piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
      (homOfLE (Fin.zero_le (1 : Fin 2))))
  exact ⟨⟨RingHom.Flat.of_bijective hb, fun n => LinearMap.IsSemilinearBaseChange.of_bijective hb
    (bijective_homotopyGroupMap_of_isInvertibleEdge n e he rfl _)⟩, RingHom.Etale.of_bijective hb⟩

/-- **Being étale is invariant under invertible maps in the homotopy category.** -/
theorem IsEtale.of_homMk_eq {x y x' y' : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} {i : SSet.Edge x' x} {j : SSet.Edge y y'}
    (hi : InfinityCat.IsInvertibleEdge i) (hj : InfinityCat.IsInvertibleEdge j)
    (h : homMk (V := (truncation 2).obj (animatedAlgebras k)) e'.toTruncated =
      homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
        homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated ≫
          homMk (V := (truncation 2).obj (animatedAlgebras k)) j.toTruncated)
    (he : IsEtale e.edge) : IsEtale e'.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i e g).2 hg.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff g j e').2 (by rw [h, hg, Category.assoc])
  exact ((isEtale_of_isInvertibleEdge i hi).comp s he).comp t (isEtale_of_isInvertibleEdge j hj)

end animatedAlgebras

end DerivedGeometry

end
