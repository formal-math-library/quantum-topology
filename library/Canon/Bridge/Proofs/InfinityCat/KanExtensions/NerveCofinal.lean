import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalDetection
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# Cofinal maps to the nerve of a category

A map to the nerve of a category `I` is cofinal as soon as its base changes to the nerves of the
categories under the objects are weakly contractible; for a map through the nerve of a functor
`F : J ⥤ I`, as soon as its base changes to the nerves of the comma categories of `F`, or of a
functor isomorphic to it, are.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.

## Main results

* `InfinityCat.KanExtensions.isCofinal_nerve_of_isContractible_under`
* `InfinityCat.KanExtensions.isCofinal_comp_nerveMap_of_isContractible_structuredArrow`
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

namespace InfinityCat.KanExtensions

noncomputable section

section Criterion

variable {C D : SSet.{u}} [Quasicategory D]

/-- A map to a quasicategory is cofinal if, at every object, its base change along some map that
lifts homotopies from the start out of a simplicial set contracting to a point over the object is
weakly contractible. -/
theorem isCofinal_of_isContractible_baseChange (f : C ⟶ D)
    (h : ∀ x : D _⦋0⦌, ∃ (W : SSet.{u}) (ω : W ⟶ D) (b : (Δ[0] : SSet.{u}) ⟶ W)
      (c : W ⊗ Δ[1] ⟶ W),
      (∀ {P : SSet.{u}} (φ : P ⟶ W) (H : P ⊗ Δ[1] ⟶ D), ι₀ ≫ H = φ ≫ ω →
        ∃ Φ : P ⊗ Δ[1] ⟶ W, ι₀ ≫ Φ = φ ∧ Φ ≫ ω = H) ∧
      b ≫ ω = SSet.yonedaEquiv.symm x ∧ ι₀ ≫ c = toPt_o W ≫ b ∧ ι₁ ≫ c = 𝟙 W ∧
      b ▷ Δ[1] ≫ c = fst _ _ ≫ b ∧
      IsContractible (baseChange.complex ω f : SSet.{u})) :
    SSet.IsCofinal f := by
  refine isCofinal_of_isContractible_underSlices f fun x => ?_
  obtain ⟨W, ω, b, c, hω, hb, hc₀, hc₁, hc, hW⟩ := h x
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration f
  obtain ⟨b', c', hb', hc₀', hc₁', hc'⟩ := exists_contraction_sliceUnderVertex x
  refine isContractible_of_isWeakEquivalence_toPt
    ((baseChange.isWeakEquivalence_toPt_iff_of_map
      (baseChange.isPullback (InfinityFoundations.sliceUnderVertexForget x) f).flip.isoPullback.hom
      (Canon.IsWeakEquivalence.of_isIso _)).1 ?_)
  exact (baseChange.isWeakEquivalence_toPt_complex_iff _ (exists_lift_sliceUnderVertex x)
    hb' hc₀' hc₁' hc' hi hq hiq).2
      ((baseChange.isWeakEquivalence_toPt_complex_iff ω hω hb hc₀ hc₁ hc hi hq hiq).1
        (isWeakEquivalence_toPt_of_isContractible hW))

end Criterion

variable {I : Type (max u v)} [Category.{v} I] (d : I)

/-- A chain under `d` is determined by its objects and its first one under `d`. -/
theorem underChain_ext {n : ℕ} {F G : ComposableArrows (Under d) n}
    (h : F ⋙ Under.forget d = G ⋙ Under.forget d) (h₀ : F.obj 0 = G.obj 0) : F = G := by
  have w : ∀ (H : ComposableArrows (Under d) n) (j : Fin (n + 1)),
      H.obj j = Under.mk ((H.obj 0).hom ≫ (H ⋙ Under.forget d).map (homOfLE (Fin.zero_le j))) :=
    fun H j => by
    generalize hA : (H.obj 0).hom ≫ (H ⋙ Under.forget d).map (homOfLE (Fin.zero_le j)) = a
    obtain rfl : (H.obj j).hom = a := (Under.w (H.map (homOfLE (Fin.zero_le j)))).symm.trans hA
    rfl
  have hobj : ∀ j, F.obj j = G.obj j := fun j => by
    rw [w F, w G]
    have key : ∀ {a b : Under d} (_ : a = b) {x y : ComposableArrows I n} (_ : x = y)
        (ha : a.right = x.obj 0) (hb : b.right = y.obj 0),
        Under.mk ((a.hom ≫ eqToHom ha) ≫ x.map (homOfLE (Fin.zero_le j))) =
          Under.mk ((b.hom ≫ eqToHom hb) ≫ y.map (homOfLE (Fin.zero_le j))) := by
      rintro a _ rfl x _ rfl _ _
      rfl
    simpa using key h₀ h rfl rfl
  refine CategoryTheory.Functor.ext hobj fun i j g => ?_
  refine Under.UnderMorphism.ext ?_
  have e := CategoryTheory.Functor.congr_hom h g
  simp only [Functor.comp_map, Under.forget_map] at e
  rw [e]
  simp [Under.eqToHom_right]

/-- The category under an object has unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_under :
    IsDiscreteLeftFibration (nerveMap (Under.forget d) : nerve (Under d) ⟶ nerve I) := by
  intro n t x hx
  let t' : ComposableArrows I n := t
  have e : (x.obj 0).right = t'.obj 0 := congrArg (fun s : ComposableArrows I 0 => s.obj 0) hx
  have hmk : ∀ (a : Under d) {b : I} (e : a.right = b), Under.mk (a.hom ≫ eqToHom e) = a := by
    rintro a b rfl
    rw [eqToHom_refl, Category.comp_id]
    rfl
  let y : ComposableArrows (Under d) n := Functor.toUnder t' d
    (fun j => ((x.obj 0).hom ≫ eqToHom e) ≫ t'.map (homOfLE (Fin.zero_le j)))
    fun g => (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((t'.map_comp _ g).symm.trans (congrArg t'.map (Subsingleton.elim _ _))))
  have hy : y.obj 0 = x.obj 0 := by
    change Under.mk (((x.obj 0).hom ≫ eqToHom e) ≫ t'.map (homOfLE (Fin.zero_le 0))) = _
    rw [show homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 _ from Subsingleton.elim _ _, t'.map_id,
      Category.comp_id]
    exact hmk (x.obj 0) e
  refine ⟨y, ⟨rfl, ComposableArrows.ext₀ hy⟩, fun z ⟨hz, hz₀⟩ => ?_⟩
  exact underChain_ext d hz
    ((congrArg (fun s : ComposableArrows (Under d) 0 => s.obj 0) hz₀).trans hy.symm)

/-- The category under an object contracts along the interval to the identity of that object,
which it keeps. -/
theorem exists_contraction_under :
    ∃ (b : (Δ[0] : SSet.{max u v}) ⟶ nerve (Under d))
      (c : nerve (Under d) ⊗ Δ[1] ⟶ nerve (Under d)),
      b ≫ nerveMap (Under.forget d) = SSet.yonedaEquiv.symm (nerveEquiv.symm d) ∧
        ι₀ ≫ c = toPt_o _ ≫ b ∧ ι₁ ≫ c = 𝟙 _ ∧ b ▷ Δ[1] ≫ c = fst _ _ ≫ b := by
  let o : Under d := Under.mk (𝟙 d)
  let α : (Functor.const (Under d)).obj o ⟶ 𝟭 (Under d) :=
    { app := fun z => Under.homMk z.hom (Category.id_comp _)
      naturality := fun z z' g => Under.UnderMorphism.ext
        ((Category.id_comp _).trans (Under.w g).symm) }
  let v : (nerve (Under d)) _⦋0⦌ := nerveEquiv.symm o
  have hc₀ : ι₀ ≫ InfinityCat.nerveHomotopy α = toPt_o _ ≫ SSet.const v := by
    rw [InfinityCat.ι₀_nerveHomotopy, InfinityCat.nerveMap_const]
    exact (SSet.comp_const _ _).symm
  have hc₁ : ι₁ ≫ InfinityCat.nerveHomotopy α = 𝟙 _ := InfinityCat.ι₁_nerveHomotopy α
  refine ⟨SSet.const v, InfinityCat.nerveHomotopy α, ?_, hc₀, hc₁,
    (cylinder_hom_ext ?_ ?_ fun x => ?_).trans (SSet.comp_const _ _).symm⟩
  · exact (SSet.const_comp v _).trans
      ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.yonedaEquiv_symm_zero _).symm)
  · rw [ι₀_comp_assoc, hc₀]
    exact (Category.assoc _ _ _).symm.trans
      ((SSet.comp_const _ v).trans (SSet.comp_const ι₀ v).symm)
  · rw [ι₁_comp_assoc, hc₁]
    exact (Category.comp_id _).trans (SSet.comp_const ι₁ v).symm
  · have e : ((SSet.const v : (Δ[0] : SSet.{max u v}) ⟶ _) ▷ Δ[1]).app _
        (((Δ[0] : SSet.{max u v}).σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :
          ((Δ[0] : SSet.{max u v}) ⊗ Δ[1]) _⦋1⦌) =
        ((nerve (Under d)).σ 0 v, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) :=
      Prod.ext ((σ_naturality_apply (SSet.const v) (n := 0) 0 x).trans
        (congrArg _ (const_app_zero v x))) rfl
    refine (congrArg ((InfinityCat.nerveHomotopy α).app _) e).trans ?_
    refine ((component_eq_app_σ (InfinityCat.nerveHomotopy α) v).symm.trans
      (component_nerveHomotopy α o)).trans ?_
    refine (congrArg ComposableArrows.mk₁
      (Under.UnderMorphism.ext rfl : α.app o = 𝟙 o)).trans ?_
    exact (InfinityCat.σ_zero_nerveEquiv_symm o).symm.trans
      (congrArg (fun θ => (nerve (Under d)).map θ v) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ _)))

/-- A map to the nerve of a category is cofinal if its base changes to the nerves of the
categories under the objects are weakly contractible. -/
theorem isCofinal_nerve_of_isContractible_under {C : SSet.{max u v}} (f : C ⟶ nerve I)
    (h : ∀ d : I, IsContractible
      (baseChange.complex (nerveMap (Under.forget d) : nerve (Under d) ⟶ nerve I) f :
        SSet.{max u v})) :
    SSet.IsCofinal f := by
  refine isCofinal_of_isContractible_baseChange f fun x => ?_
  obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, c, hb, hc₀, hc₁, hc⟩ := exists_contraction_under d
  have hω : SSet.leftFibrations (nerveMap (Under.forget d) : nerve (Under d) ⟶ nerve I) :=
    (isDiscreteLeftFibration_under d).leftFibrations
  refine ⟨_, nerveMap (Under.forget d), b, c, fun {P} φ H hφ => ?_, hb, hc₀, hc₁, hc, h d⟩
  obtain ⟨Φ, h₁, -, h₂⟩ := hω.exists_homotopy_lift (⊥ : P.Subcomplex).ι H
    (fst _ _ ≫ (⊥ : P.Subcomplex).ι ≫ φ) φ
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun y => y.1.2.elim) hφ.symm
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun y => y.2.elim)
  exact ⟨Φ, h₂, h₁⟩

section Comp

variable {J : Type (max u v)} [Category.{v} J] {F G : J ⥤ I} (θ : F ≅ G)

/-- An object of a comma category, as an object under `d`. -/
def toUnderObj : StructuredArrow d G ⥤ Under d where
  obj X := Under.mk (X.hom ≫ θ.inv.app X.right)
  map {X X'} φ := Under.homMk (F.map φ.right)
    ((Category.assoc _ _ _).trans ((congrArg (X.hom ≫ ·) (θ.inv.naturality φ.right).symm).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ θ.inv.app X'.right) (StructuredArrow.w φ)))))
  map_id X := Under.UnderMorphism.ext (F.map_id _)
  map_comp φ φ' := Under.UnderMorphism.ext (F.map_comp φ.right φ'.right)

/-- A map through the nerve of a functor is cofinal if its base changes to the nerves of the comma
categories of an isomorphic functor are weakly contractible. -/
theorem isCofinal_comp_nerveMap_of_isContractible_structuredArrow (θ : F ≅ G) {C : SSet.{max u v}}
    (g : C ⟶ nerve J)
    (h : ∀ d : I, IsContractible (baseChange.complex
      (nerveMap (StructuredArrow.proj d G) : nerve (StructuredArrow d G) ⟶ nerve J) g :
        SSet.{max u v})) :
    SSet.IsCofinal (g ≫ nerveMap F) := by
  refine isCofinal_nerve_of_isContractible_under _ fun d => ?_
  let Φ : (baseChange.complex (nerveMap (StructuredArrow.proj d G)) g : SSet.{max u v}) ⟶
      baseChange.complex (nerveMap (Under.forget d)) (g ≫ nerveMap F) :=
    Subcomplex.lift ((baseChange.complex (nerveMap (StructuredArrow.proj d G)) g).ι ≫
      C ◁ nerveMap (toUnderObj d θ)) (by
      rintro m _ ⟨x, rfl⟩
      exact congrArg ((nerveMap F).app m) x.2)
  have : IsIso Φ := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun m => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · rintro ⟨⟨c, σ⟩, hσ⟩ ⟨⟨c', σ'⟩, hσ'⟩ he
      have he' := congrArg Subtype.val he
      obtain rfl : c = c' := congrArg Prod.fst he'
      have h₁ : (σ : ComposableArrows _ _) ⋙ StructuredArrow.proj d G =
          (σ' : ComposableArrows _ _) ⋙ StructuredArrow.proj d G := hσ.symm.trans hσ'
      have h₂ : (σ : ComposableArrows _ _) ⋙ toUnderObj d θ =
          (σ' : ComposableArrows _ _) ⋙ toUnderObj d θ := congrArg Prod.snd he'
      have inj : ∀ {a b : StructuredArrow d G}, a.right = b.right →
          (toUnderObj d θ).obj a = (toUnderObj d θ).obj b → a = b := by
        rintro ⟨l, r, p⟩ ⟨l', r', p'⟩ (rfl : r = r') e
        cases Subsingleton.elim l l'
        have e' : HEq (p ≫ θ.inv.app r) (p' ≫ θ.inv.app r) :=
          congr_arg_heq (fun z : Under d => z.hom) e
        obtain rfl : p = p' := (cancel_mono (θ.inv.app r)).1 (eq_of_heq e')
        rfl
      have key : ∀ σ σ' : ComposableArrows (StructuredArrow d G) m.unop.len,
          σ ⋙ StructuredArrow.proj d G = σ' ⋙ StructuredArrow.proj d G →
          σ ⋙ toUnderObj d θ = σ' ⋙ toUnderObj d θ → σ = σ' := fun σ σ' h₁ h₂ =>
        CategoryTheory.Functor.ext (fun j => inj (CategoryTheory.Functor.congr_obj h₁ j)
          (CategoryTheory.Functor.congr_obj h₂ j)) fun i j φ => by
          refine StructuredArrow.ext _ _ ?_
          refine Eq.trans (CategoryTheory.Functor.congr_hom h₁ φ) ?_
          simp [StructuredArrow.eqToHom_right]
          rfl
      exact Subtype.ext (Prod.ext rfl (key σ σ' h₁ h₂))
    · rintro ⟨⟨c, τ⟩, hτ⟩
      let τ' : ComposableArrows (Under d) m.unop.len := τ
      let κ : ComposableArrows J m.unop.len := g.app m c
      have hτ' : κ ⋙ F = τ' ⋙ Under.forget d := hτ
      let σ : ComposableArrows (StructuredArrow d G) m.unop.len :=
        { obj := fun j => StructuredArrow.mk ((τ'.obj j).hom ≫
            eqToHom (CategoryTheory.Functor.congr_obj hτ' j).symm ≫ θ.hom.app (κ.obj j))
          map := fun {i j} φ => StructuredArrow.homMk (κ.map φ) (by
            have e : (τ'.map φ).right = eqToHom (CategoryTheory.Functor.congr_obj hτ' i).symm ≫
                F.map (κ.map φ) ≫ eqToHom (CategoryTheory.Functor.congr_obj hτ' j) :=
              CategoryTheory.Functor.congr_hom hτ'.symm φ
            have w := Under.w (τ'.map φ)
            dsimp
            rw [← w, e]
            have key : ∀ {a a' : I} {p q : J} (f : p ⟶ q) (e₁ : a = F.obj p) (e₂ : F.obj q = a')
                (e₃ : a' = F.obj q) (x : d ⟶ a),
                (x ≫ eqToHom e₁ ≫ θ.hom.app p) ≫ G.map f =
                  (x ≫ eqToHom e₁ ≫ F.map f ≫ eqToHom e₂) ≫ eqToHom e₃ ≫ θ.hom.app q := by
              rintro a a' p q f rfl rfl e₃ x
              simp [θ.hom.naturality]
            exact key (κ.map φ) _ _ _ _)
          map_id := fun j => StructuredArrow.ext _ _ (κ.map_id j)
          map_comp := fun φ ψ => StructuredArrow.ext _ _ (κ.map_comp φ ψ) }
      refine ⟨⟨(c, σ), rfl⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      refine underChain_ext d hτ' ?_
      have hmk : ∀ (a : Under d) (b : J) (e : a.right = F.obj b),
          Under.mk ((a.hom ≫ eqToHom e ≫ θ.hom.app b) ≫ θ.inv.app b) = a := fun a b e => by
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
        generalize F.obj b = c at e
        subst e
        rw [eqToHom_refl, Category.comp_id]
        rfl
      exact hmk (τ'.obj 0) (κ.obj 0) _
  exact isContractible_of_isWeakEquivalence_toPt
    ((baseChange.isWeakEquivalence_toPt_iff_of_map Φ (Canon.IsWeakEquivalence.of_isIso _)).1
      (isWeakEquivalence_toPt_of_isContractible (h d)))

end Comp

end

end InfinityCat.KanExtensions
