import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Brown representability

Let `C` be a triangulated category with coproducts detected by a small family of compact objects.
A cohomological functor from `C` to abelian groups is representable if it sends coproducts to
products and its values at the generators form small sets.  One attaches cells for all elements at
the shifted generators, kills the relations one step after another, and takes the telescope.

See more: Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
representability*, Theorem 3.1.

## Main definitions and results

* `CategoryTheory.Triangulated.representedAt`: the objects at which an element is universal.
* `CategoryTheory.Triangulated.exists_universalElement`: the universal element.
-/

universe w v v' u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick Opposite
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] {K : Cᵒᵖ ⥤ AddCommGrpCat.{v'}}

/-- The objects `X` at which every element comes from a unique map to `Z` along the element `ε`. -/
def representedAt {Z : C} (ε : K.obj (op Z)) : ObjectProperty C :=
  fun X => Function.Bijective fun f : X ⟶ Z => K.map f.op ε

theorem map_comp_op_apply {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : K.obj (op Z)) :
    K.map (f ≫ g).op x = K.map f.op (K.map g.op x) := by
  rw [op_comp, K.map_comp, ConcreteCategory.comp_apply]

instance {Z : C} (ε : K.obj (op Z)) : (representedAt ε).IsClosedUnderIsomorphisms where
  of_iso {X X'} e hX := by
    have h (f : X' ⟶ Z) : K.map f.op ε = K.map e.inv.op (K.map (e.hom ≫ f).op ε) := by
      rw [← map_comp_op_apply, e.inv_hom_id_assoc]
    have he (x : K.obj (op X')) : K.map e.inv.op (K.map e.hom.op x) = x := by
      rw [← map_comp_op_apply, e.inv_hom_id, op_id, K.map_id]
      rfl
    refine ⟨fun f g hfg => ?_, fun k => ?_⟩
    · rw [← cancel_epi e.hom]
      refine hX.1 ?_
      show K.map (e.hom ≫ f).op ε = K.map (e.hom ≫ g).op ε
      rw [map_comp_op_apply, map_comp_op_apply]
      exact congrArg _ hfg
    · obtain ⟨f, hf⟩ := hX.2 (K.map e.hom.op k)
      refine ⟨e.inv ≫ f, ?_⟩
      show K.map (e.inv ≫ f).op ε = k
      rw [map_comp_op_apply, show K.map f.op ε = K.map e.hom.op k from hf, he]

variable (K) in
/-- The functor sends coproducts to products. -/
def SendsCoproducts : Prop :=
  ∀ (J : Type w) (Y : J → C) [HasCoproduct Y], Function.Bijective
    fun (x : K.obj (op (∐ Y))) (j : J) => K.map (Sigma.ι Y j).op x

/-- Being represented is closed under coproducts. -/
theorem representedAt_isClosedUnderColimitsOfShape (hK : SendsCoproducts.{w} K)
    [HasCoproducts.{w} C] {Z : C} (ε : K.obj (op Z)) (J : Type w) :
    (representedAt ε).IsClosedUnderColimitsOfShape (Discrete J) := by
  refine ⟨fun X ⟨p⟩ => ?_⟩
  let Y (j : J) : C := p.diag.obj ⟨j⟩
  let e : ∐ Y ≅ X := (colimit.isColimit (Discrete.functor Y)).coconePointsIsoOfNatIso p.isColimit
    (Discrete.natIso fun _ => Iso.refl _)
  refine (representedAt ε).prop_of_iso e ⟨fun f g hfg => ?_, fun x => ?_⟩
  · refine Sigma.hom_ext _ _ fun j => (p.prop_diag_obj ⟨j⟩).1 ?_
    show K.map (Sigma.ι Y j ≫ f).op ε = K.map (Sigma.ι Y j ≫ g).op ε
    rw [map_comp_op_apply, map_comp_op_apply]
    exact congrArg _ hfg
  · choose f hf using fun j => (p.prop_diag_obj ⟨j⟩).2 (K.map (Sigma.ι Y j).op x)
    refine ⟨Sigma.desc f, (hK J Y).1 (funext fun j => ?_)⟩
    show K.map (Sigma.ι Y j).op (K.map (Sigma.desc f).op ε) = K.map (Sigma.ι Y j).op x
    rw [← map_comp_op_apply, Sigma.ι_desc]
    exact hf j

section Additive

variable [Preadditive C] [K.Additive]

theorem map_sub_op_apply {X Y : C} (f g : X ⟶ Y) (x : K.obj (op Y)) :
    K.map (f - g).op x = K.map f.op x - K.map g.op x := by
  rw [op_sub, K.map_sub]
  rfl

theorem map_add_op_apply {X Y : C} (f g : X ⟶ Y) (x : K.obj (op Y)) :
    K.map (f + g).op x = K.map f.op x + K.map g.op x := by
  rw [op_add, K.map_add]
  rfl

theorem map_zero_op_apply {X Y : C} (x : K.obj (op Y)) : K.map (0 : X ⟶ Y).op x = 0 := by
  rw [op_zero, K.map_zero]
  rfl

end Additive

variable [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

variable (K) in
/-- The functor is exact at the middle objects of triangles. -/
def IsCohomological : Prop :=
  ∀ T ∈ distTriang C, ∀ x : K.obj (op T.obj₂), K.map T.mor₁.op x = 0 →
    ∃ y : K.obj (op T.obj₃), K.map T.mor₂.op y = x

variable [K.Additive]

/-- The five lemma: being represented passes to the middle of a triangle. -/
theorem representedAt_obj₂ (hK : IsCohomological K) {Z : C} (ε : K.obj (op Z)) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₁ : representedAt ε T.obj₁)
    (h₁' : representedAt ε (T.obj₁⟦(1 : ℤ)⟧))
    (h₃ : representedAt ε T.obj₃) (h₃' : representedAt ε (T.obj₃⟦(-1 : ℤ)⟧)) :
    representedAt ε T.obj₂ := by
  refine ⟨fun f f' hff => sub_eq_zero.1 ?_, fun y => ?_⟩
  · have hf : K.map (f - f').op ε = 0 := by rw [map_sub_op_apply, sub_eq_zero]; exact hff
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (f - f') (h₁.1 (by
      show K.map (T.mor₁ ≫ (f - f')).op ε = K.map (0 : T.obj₁ ⟶ Z).op ε
      rw [map_comp_op_apply, hf, map_zero, map_zero_op_apply]))
    obtain ⟨η, hη⟩ := hK _ (rot_of_distTriang _ hT) (K.map g.op ε) (by
      show K.map T.mor₂.op (K.map g.op ε) = 0
      rw [← map_comp_op_apply, ← hg, hf])
    obtain ⟨k, hk⟩ := h₁'.2 η
    have hg' : g = T.mor₃ ≫ k := h₃.1 (by
      show K.map g.op ε = K.map (T.mor₃ ≫ k).op ε
      rw [map_comp_op_apply]
      exact hη.symm.trans (congrArg (K.map T.mor₃.op) hk.symm))
    rw [hg, hg', comp_distTriang_mor_zero₂₃_assoc _ hT, zero_comp]
  · obtain ⟨a, ha⟩ := h₁.2 (K.map T.mor₁.op y)
    have hinv := inv_rot_of_distTriang _ hT
    obtain ⟨b, rfl⟩ : ∃ b : T.obj₂ ⟶ Z, a = T.mor₁ ≫ b :=
      Triangle.yoneda_exact₂ _ hinv a (h₃'.1 (by
        let m : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
        have hm : m ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hinv
        show K.map (m ≫ a).op ε = K.map (0 : T.obj₃⟦(-1 : ℤ)⟧ ⟶ Z).op ε
        rw [map_comp_op_apply, show K.map a.op ε = K.map T.mor₁.op y from ha, ← map_comp_op_apply,
          hm, map_zero_op_apply, map_zero_op_apply]))
    obtain ⟨ζ, hζ⟩ := hK T hT (y - K.map b.op ε) (by
      rw [map_sub, ← map_comp_op_apply, sub_eq_zero]
      exact ha.symm)
    obtain ⟨c, rfl⟩ := h₃.2 ζ
    refine ⟨b + T.mor₂ ≫ c, ?_⟩
    show K.map (b + T.mor₂ ≫ c).op ε = y
    rw [map_add_op_apply, map_comp_op_apply]
    exact (congrArg _ hζ).trans (add_sub_cancel _ _)

variable [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C] {ι : Type w} (G : ι → C)

/-- An element is universal if it is so at the shifted generators. -/
theorem representedAt_of_generators (hK : IsCohomological K) (hP : SendsCoproducts.{w} K)
    (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    {Z : C} {ε : K.obj (op Z)} (hε : ∀ (i : ι) (n : ℤ), representedAt ε ((G i)⟦n⟧)) (X : C) :
    representedAt ε X := by
  let P : ObjectProperty C := fun X => ∀ n : ℤ, representedAt ε (X⟦n⟧)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX n =>
    (representedAt ε).prop_of_iso ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : P.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun m => ⟨fun X hX n =>
        (representedAt ε).prop_of_iso ((shiftFunctorAdd C m n).app X) (hX (m + n))⟩ }
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    representedAt_obj₂ hK ε (Triangle.shift_distinguished T hT n) (h₁ n)
      ((representedAt ε).prop_of_iso ((shiftFunctorAdd C n 1).app T.obj₁) (h₁ _)) (h₃ n)
      ((representedAt ε).prop_of_iso ((shiftFunctorAdd C n (-1)).app T.obj₃) (h₃ _))
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n => by
        have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
        refine ⟨fun f g _ => hz.eq_of_src f g, fun k => ⟨0, ?_⟩⟩
        have hk : K.map (𝟙 ((shiftFunctor C n).obj 0)).op k = 0 := by
          rw [hz.eq_of_src (𝟙 _) 0, map_zero_op_apply]
        show K.map (0 : (shiftFunctor C n).obj 0 ⟶ Z).op ε = k
        rw [map_zero_op_apply, ← hk, op_id, K.map_id]
        rfl⟩ }
  have : ∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun X ⟨p⟩ n => (representedAt_isClosedUnderColimitsOfShape hP ε J).colimitsOfShape_le
      _ ⟨⟨p.toColimitPresentation.map (shiftFunctor C n), fun j => p.prop_diag_obj j n⟩⟩⟩
  refine (representedAt ε).prop_of_iso ((shiftFunctorZero C ℤ).app X) ?_
  let U : ObjectProperty C := fun _ => True
  have : U.IsClosedUnderIsomorphisms := ⟨fun _ _ => trivial⟩
  have : U.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun _ => ⟨fun _ _ => trivial⟩ }
  have : U.IsTriangulatedClosed₂ := .mk' fun _ _ _ _ => trivial
  have : U.IsTriangulated := { exists_zero := ⟨0, isZero_zero C, trivial⟩ }
  have : ∀ J : Type w, U.IsClosedUnderColimitsOfShape (Discrete J) := fun _ =>
    ⟨fun _ _ => trivial⟩
  refine localizing_le G P hε X
    (le_localizing G hG U (fun _ => trivial) (fun Z _ hZ => hdetect Z hZ) X trivial) 0

variable [∀ (i : ι) (n : ℤ), Small.{w} (K.obj (op ((G i)⟦n⟧)))]

/-- **Brown representability.**  A cohomological functor on a compactly generated triangulated
category that sends coproducts to products has a universal element. -/
theorem exists_universalElement (hK : IsCohomological K) (hP : SendsCoproducts.{w} K)
    (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) :
    ∃ (Z : C) (ε : K.obj (op Z)), ∀ X, representedAt ε X := by
  classical
  -- killing the relations of one stage
  have hstep : ∀ p : Σ' X : C, K.obj (op X), ∃ (q : Σ' X : C, K.obj (op X)) (s : p.1 ⟶ q.1),
      K.map s.op q.2 = p.2 ∧
        ∀ (i : ι) (n : ℤ) (g : (G i)⟦n⟧ ⟶ p.1), K.map g.op p.2 = 0 → g ≫ s = 0 := by
    rintro ⟨X, e⟩
    let I := Σ i : ι, Σ n : ULift.{w} ℤ,
      {g : Shrink.{w} ((G i)⟦n.down⟧ ⟶ X) // K.map ((equivShrink _).symm g).op e = 0}
    let q : (∐ fun a : I => (G a.1)⟦a.2.1.down⟧) ⟶ X :=
      Sigma.desc fun a => (equivShrink _).symm a.2.2.1
    obtain ⟨X', s, δ, hT⟩ := distinguished_cocone_triangle q
    have hq : K.map q.op e = 0 := (hP _ _).1 (funext fun a : I => by
      show K.map (Sigma.ι (fun a : I => (G a.1)⟦a.2.1.down⟧) a).op (K.map q.op e) = K.map _ 0
      rw [← map_comp_op_apply, map_zero, Sigma.ι_desc]
      exact a.2.2.2)
    obtain ⟨e', he'⟩ := hK _ hT e hq
    refine ⟨⟨X', e'⟩, s, he', fun i n g hg => ?_⟩
    have h₀ : g = Sigma.ι (fun a : I => (G a.1)⟦a.2.1.down⟧)
        ⟨i, ⟨n⟩, equivShrink _ g, by simpa using hg⟩ ≫ q := by simp [q]
    rw [h₀, assoc]
    exact (congrArg (_ ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero
  choose next s hs hskill using hstep
  -- the first stage hits every element
  let I₀ := Σ i : ι, Σ n : ULift.{w} ℤ, Shrink.{w} (K.obj (op ((G i)⟦n.down⟧)))
  obtain ⟨e₀, he₀⟩ := (hP I₀ fun a => (G a.1)⟦a.2.1.down⟧).2 fun a => (equivShrink _).symm a.2.2
  let seq : ℕ → Σ' X : C, K.obj (op X) := fun n => Nat.rec ⟨_, e₀⟩ (fun _ p => next p) n
  let W : ℕ → C := fun n => (seq n).1
  let t : ∀ n, W n ⟶ W (n + 1) := fun n => s (seq n)
  let T := fun n : ULift.{w} ℕ => W n.down
  let d : ∐ T ⟶ ∐ T := telescopeMap W t
  obtain ⟨Z, φ, δ, hZ⟩ := distinguished_cocone_triangle d
  obtain ⟨eAll, heAll'⟩ := (hP _ T).2 fun n => (seq n.down).2
  have heAll (n) : K.map (Sigma.ι T n).op eAll = (seq n.down).2 := congrFun heAll' n
  have hd : K.map d.op eAll = 0 := (hP _ T).1 (funext fun ⟨k⟩ => by
    show K.map (Sigma.ι T ⟨k⟩).op (K.map d.op eAll) = K.map _ 0
    have : Sigma.ι T ⟨k⟩ ≫ d = Sigma.ι T ⟨k⟩ - t k ≫ Sigma.ι T ⟨k + 1⟩ := Sigma.ι_desc _ _
    rw [← map_comp_op_apply, map_zero, this, map_sub_op_apply, map_comp_op_apply, heAll, heAll,
      sub_eq_zero]
    exact (hs (seq k)).symm)
  obtain ⟨ε, hε⟩ : ∃ ε : K.obj (op Z), K.map φ.op ε = eAll := hK _ hZ eAll hd
  have hφ : ∀ k : ℕ, Sigma.ι T ⟨k⟩ ≫ φ = t k ≫ Sigma.ι T ⟨k + 1⟩ ≫ φ := fun k => by
    have h₀ : Sigma.ι T ⟨k⟩ ≫ d ≫ φ = 0 := by
      rw [show d ≫ φ = 0 from comp_distTriang_mor_zero₁₂ _ hZ, comp_zero]
    rw [← sub_eq_zero]
    simpa [d, telescopeMap, T, Preadditive.sub_comp] using h₀
  have hto : ∀ {k N : ℕ}, k ≤ N →
      Sigma.ι T ⟨k⟩ ≫ φ = stepTo W t k N ≫ Sigma.ι T ⟨N⟩ ≫ φ := by
    intro k N hkN
    induction N, hkN using Nat.le_induction with
    | base => rw [stepTo_self, id_comp]
    | succ N hkN ih => rw [ih, hφ N, ← stepTo_comp W t hkN, assoc]
  refine ⟨Z, ε, representedAt_of_generators G hK hP hG hdetect fun i n => ?_⟩
  have hX : factorsFiniteSums.{w} C ((G i)⟦n⟧) :=
    (factorsFiniteSums.{w} C).le_shift n _ (hG i)
  refine ⟨fun f f' hff => sub_eq_zero.1 ?_, fun x => ?_⟩
  · have hf : K.map (f - f').op ε = 0 := by rw [map_sub_op_apply, sub_eq_zero]; exact hff
    generalize f - f' = g at hf ⊢
    have hgδ : g ≫ δ = 0 := by
      let a := (shiftEquiv C (1 : ℤ)).symm.toAdjunction
      have hzero : ∀ A B : C, (a.homEquiv A B).symm 0 = 0 := fun A B => by
        rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
      apply (a.homEquiv ((G i)⟦n⟧) (∐ T)).symm.injective
      refine Eq.trans ?_ (hzero _ _).symm
      obtain ⟨b, hb⟩ := (factorsFiniteSums.{w} C).le_shift (-1 : ℤ) _ hX T
        ((a.homEquiv ((G i)⟦n⟧) (∐ T)).symm (g ≫ δ))
      have h1 : (a.homEquiv ((G i)⟦n⟧) (∐ T)).symm (g ≫ δ) ≫ d = 0 := by
        refine (a.homEquiv_naturality_right_symm (g ≫ δ) d).symm.trans ?_
        refine (congrArg (a.homEquiv _ (∐ T)).symm ?_).trans (hzero _ _)
        exact (assoc g δ _).trans
          ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₃₁ _ hZ)).trans comp_zero)
      have hproj : ∀ m : ULift.{w} ℕ,
          (a.homEquiv ((G i)⟦n⟧) (∐ T)).symm (g ≫ δ) ≫ sigmaProj T m = 0 := fun m =>
        (congrArg (_ ≫ ·) (telescopeMap_telescopeTo W t m.down)).symm.trans
          ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans zero_comp))
      refine hb.symm.trans ((congrArg (_ ≫ ·) rfl).trans ((Preadditive.comp_sum _ _ _).trans
        (Finset.sum_eq_zero fun m _ => ?_)))
      exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hproj m)).trans zero_comp)
    obtain ⟨l, rfl⟩ : ∃ l : (G i)⟦n⟧ ⟶ ∐ T, g = l ≫ φ := Triangle.coyoneda_exact₃ _ hZ g hgδ
    obtain ⟨a, ha⟩ := hX T l
    obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ a, k.down ≤ N :=
      ⟨a.sup (fun k => k.down),
        fun k hk => Finset.le_sup (f := fun k : ULift.{w} ℕ => k.down) hk⟩
    let h := ∑ k ∈ a, (l ≫ sigmaProj T k) ≫ stepTo W t k.down N
    have hl : l ≫ φ = h ≫ Sigma.ι T ⟨N⟩ ≫ φ := by
      conv_lhs => rw [← ha]
      simp only [h, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp, assoc]
      exact Finset.sum_congr rfl fun k hk => by rw [hto (hN k hk)]
    rw [hl] at hf ⊢
    have hh : K.map h.op (seq N).2 = 0 := by
      rw [← heAll ⟨N⟩, ← hε, ← hf, map_comp_op_apply, map_comp_op_apply]
    rw [hφ N, ← assoc, show h ≫ t N = 0 from hskill (seq N) i n h hh, zero_comp]
  · refine ⟨Sigma.ι (fun a : I₀ => (G a.1)⟦a.2.1.down⟧) ⟨i, ⟨n⟩, equivShrink _ x⟩ ≫
      Sigma.ι T ⟨0⟩ ≫ φ, ?_⟩
    show K.map _ ε = x
    rw [map_comp_op_apply, map_comp_op_apply, hε, heAll]
    exact (congrFun he₀ ⟨i, ⟨n⟩, equivShrink _ x⟩).trans ((equivShrink _).symm_apply_apply x)

end CategoryTheory.Triangulated
