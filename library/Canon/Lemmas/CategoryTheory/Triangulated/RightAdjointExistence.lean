import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Right adjoints out of compactly generated triangulated categories

Let `F : C ⥤ D` be a triangulated functor preserving coproducts, where `C` is a triangulated
category with coproducts detected by a small family of compact objects. Then `F` has a right
adjoint (Neeman's form of Brown representability): for `Y : D` one attaches cells for all maps
from the images of the shifted generators to `Y`, kills the relations one step after another,
and takes the telescope.  Only the maps out of these images need to form small sets.

## Main results

* `CategoryTheory.Triangulated.exists_corepresentation`: the value of the right adjoint.
* `CategoryTheory.Triangulated.isLeftAdjoint_of_compact_generators`: the right adjoint exists.
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)

/-- The objects `X` from which composing with `ε : F Z ⟶ Y` identifies maps to `Z` with maps from
the image of `X` to `Y`. -/
def bijectiveFrom {Z : C} {Y : D} (ε : F.obj Z ⟶ Y) : ObjectProperty C :=
  fun X => Function.Bijective fun f : X ⟶ Z => F.map f ≫ ε

variable {F}

instance {Z : C} {Y : D} (ε : F.obj Z ⟶ Y) : (bijectiveFrom F ε).IsClosedUnderIsomorphisms where
  of_iso {X X'} e hX := by
    refine ⟨fun f g hfg => ?_, fun k => ?_⟩
    · rw [← cancel_epi e.hom]
      refine hX.1 ?_
      simp only [F.map_comp, assoc] at hfg ⊢
      rw [hfg]
    · obtain ⟨f, hf⟩ := hX.2 (F.map e.hom ≫ k)
      refine ⟨e.inv ≫ f, ?_⟩
      change F.map (e.inv ≫ f) ≫ ε = k
      rw [F.map_comp, assoc, show F.map f ≫ ε = F.map e.hom ≫ k from hf, ← F.map_comp_assoc]
      simp

/-- Being bijective is closed under the colimits of each shape that `F` preserves. -/
lemma bijectiveFrom_isClosedUnderColimitsOfShape {Z : C} {Y : D} (ε : F.obj Z ⟶ Y) (J : Type*)
    [Category* J] [PreservesColimitsOfShape J F] :
    (bijectiveFrom F ε).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X ⟨p⟩ => ⟨fun f g hfg => p.isColimit.hom_ext fun j => ?_, fun k => ?_⟩⟩
  · refine (p.prop_diag_obj j).1 ?_
    simp only [F.map_comp, assoc] at hfg ⊢
    rw [hfg]
  · choose f hf using fun j => (p.prop_diag_obj j).2 (F.map (p.ι.app j) ≫ k)
    refine ⟨p.isColimit.desc ⟨Z, ⟨f, fun i j a => ?_⟩⟩,
      (isColimitOfPreserves F p.isColimit).hom_ext fun j => ?_⟩
    · refine (p.prop_diag_obj i).1 ?_
      dsimp
      rw [comp_id, F.map_comp, assoc, show F.map (f j) ≫ ε = _ from hf j,
        show F.map (f i) ≫ ε = _ from hf i, ← F.map_comp_assoc, p.w a]
    · change F.map (p.ι.app j) ≫ F.map _ ≫ ε = F.map (p.ι.app j) ≫ k
      rw [← F.map_comp_assoc]
      exact (congrArg (F.map · ≫ ε) (p.isColimit.fac _ j)).trans (hf j)

variable [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]

/-- The five lemma: bijectivity passes to the middle of a triangle. -/
lemma bijectiveFrom_obj₂ {Z : C} {Y : D} (ε : F.obj Z ⟶ Y) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₁ : bijectiveFrom F ε T.obj₁)
    (h₁' : bijectiveFrom F ε (T.obj₁⟦(1 : ℤ)⟧))
    (h₃ : bijectiveFrom F ε T.obj₃) (h₃' : bijectiveFrom F ε (T.obj₃⟦(-1 : ℤ)⟧)) :
    bijectiveFrom F ε T.obj₂ := by
  have hFT := F.map_distinguished T hT
  refine ⟨fun f f' hff => sub_eq_zero.1 ?_, fun k => ?_⟩
  · have hf : F.map (f - f') ≫ ε = 0 := by
      rw [F.map_sub, Preadditive.sub_comp, sub_eq_zero]; exact hff
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (f - f') (h₁.1 (by
      change F.map (T.mor₁ ≫ (f - f')) ≫ ε = F.map 0 ≫ ε
      rw [F.map_comp, assoc, hf, comp_zero, F.map_zero, zero_comp]))
    obtain ⟨η, hη⟩ : ∃ η : (F.obj T.obj₁)⟦(1 : ℤ)⟧ ⟶ Y, F.map g ≫ ε =
        (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ η :=
      Triangle.yoneda_exact₃ _ hFT (F.map g ≫ ε) (by
        change F.map T.mor₂ ≫ F.map g ≫ ε = 0
        rw [← F.map_comp_assoc, ← hg, hf])
    obtain ⟨k, hk⟩ := h₁'.2 ((F.commShiftIso (1 : ℤ)).hom.app T.obj₁ ≫ η)
    have hg' : g = T.mor₃ ≫ k := h₃.1 (by
      change F.map g ≫ ε = F.map (T.mor₃ ≫ k) ≫ ε
      rw [hη, F.map_comp, assoc, assoc]
      exact congrArg (F.map T.mor₃ ≫ ·) hk.symm)
    rw [hg, hg', comp_distTriang_mor_zero₂₃_assoc _ hT, zero_comp]
  · obtain ⟨a, ha⟩ := h₁.2 (F.map T.mor₁ ≫ k)
    have hinv := inv_rot_of_distTriang _ hT
    obtain ⟨b, rfl⟩ : ∃ b : T.obj₂ ⟶ Z, a = T.mor₁ ≫ b :=
      Triangle.yoneda_exact₂ _ hinv a (h₃'.1 (by
        let m : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
        have hm : m ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hinv
        change F.map (m ≫ a) ≫ ε = F.map (0 : T.obj₃⟦(-1 : ℤ)⟧ ⟶ Z) ≫ ε
        rw [F.map_comp, assoc, show F.map a ≫ ε = F.map T.mor₁ ≫ k from ha, ← F.map_comp_assoc,
          hm, F.map_zero, zero_comp, F.map_zero, zero_comp]))
    obtain ⟨ζ, hζ⟩ : ∃ ζ : F.obj T.obj₃ ⟶ Y, k - F.map b ≫ ε = F.map T.mor₂ ≫ ζ :=
      Triangle.yoneda_exact₂ _ hFT _ (by
        change F.map T.mor₁ ≫ (k - F.map b ≫ ε) = 0
        rw [Preadditive.comp_sub, ← F.map_comp_assoc, sub_eq_zero]
        exact ha.symm)
    obtain ⟨c, rfl⟩ := h₃.2 ζ
    refine ⟨b + T.mor₂ ≫ c, ?_⟩
    change F.map (b + T.mor₂ ≫ c) ≫ ε = k
    rw [F.map_add, Preadditive.add_comp, F.map_comp, assoc, ← hζ, add_sub_cancel]

variable [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {ι : Type w} (G : ι → C)
  [∀ (i : ι) (n : ℤ) (Y : D), Small.{w} (F.obj ((G i)⟦n⟧) ⟶ Y)]

/-- An exact coproduct preserving functor out of a compactly generated triangulated category
has a universal map to each object of its target. -/
theorem exists_corepresentation (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) (Y : D) :
    ∃ (Z : C) (ε : F.obj Z ⟶ Y), ∀ X, bijectiveFrom F ε X := by
  classical
  -- killing the relations of one stage
  have hstep : ∀ p : Σ' X : C, F.obj X ⟶ Y, ∃ (q : Σ' X : C, F.obj X ⟶ Y) (s : p.1 ⟶ q.1),
      F.map s ≫ q.2 = p.2 ∧
        ∀ (i : ι) (n : ℤ) (g : (G i)⟦n⟧ ⟶ p.1), F.map g ≫ p.2 = 0 → g ≫ s = 0 := by
    rintro ⟨X, e⟩
    let I := Σ i : ι, Σ n : ULift.{w} ℤ,
      {g : Shrink.{w} ((G i)⟦n.down⟧ ⟶ X) // F.map ((equivShrink _).symm g) ≫ e = 0}
    let q : (∐ fun a : I => (G a.1)⟦a.2.1.down⟧) ⟶ X :=
      Sigma.desc fun a => (equivShrink _).symm a.2.2.1
    obtain ⟨X', s, δ, hT⟩ := distinguished_cocone_triangle q
    have hq : F.map q ≫ e = 0 := (isColimitOfPreserves F
      (coproductIsCoproduct fun a : I => (G a.1)⟦a.2.1.down⟧)).hom_ext fun ⟨a⟩ => by
        change F.map (Sigma.ι (fun a : I => (G a.1)⟦a.2.1.down⟧) a) ≫ F.map q ≫ e = _ ≫ 0
        rw [← F.map_comp_assoc, comp_zero, Sigma.ι_desc]
        exact a.2.2.2
    obtain ⟨e', he'⟩ : ∃ e' : F.obj X' ⟶ Y, e = F.map s ≫ e' :=
      Triangle.yoneda_exact₂ _ (F.map_distinguished _ hT) e hq
    refine ⟨⟨X', e'⟩, s, he'.symm, fun i n g hg => ?_⟩
    have h₀ : g = Sigma.ι (fun a : I => (G a.1)⟦a.2.1.down⟧)
        ⟨i, ⟨n⟩, equivShrink _ g, by simpa using hg⟩ ≫ q := by simp [q]
    rw [h₀, assoc]
    exact (congrArg (_ ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero
  choose next s hs hskill using hstep
  -- the first stage hits every map
  let I₀ := Σ i : ι, Σ n : ULift.{w} ℤ, Shrink.{w} (F.obj ((G i)⟦n.down⟧) ⟶ Y)
  let hc₀ := isColimitOfPreserves F (coproductIsCoproduct fun a : I₀ => (G a.1)⟦a.2.1.down⟧)
  let e₀ := hc₀.desc ⟨Y, Discrete.natTrans fun ⟨a⟩ =>
    (equivShrink (F.obj ((G a.1)⟦a.2.1.down⟧) ⟶ Y)).symm a.2.2⟩
  let seq : ℕ → Σ' X : C, F.obj X ⟶ Y := fun n => Nat.rec ⟨_, e₀⟩ (fun _ p => next p) n
  let W : ℕ → C := fun n => (seq n).1
  let t : ∀ n, W n ⟶ W (n + 1) := fun n => s (seq n)
  let T := fun n : ULift.{w} ℕ => W n.down
  let d : ∐ T ⟶ ∐ T := telescopeMap W t
  obtain ⟨Z, φ, δ, hZ⟩ := distinguished_cocone_triangle d
  let hcT := isColimitOfPreserves F (coproductIsCoproduct T)
  let eAll : F.obj (∐ T) ⟶ Y := hcT.desc ⟨Y, Discrete.natTrans fun ⟨n⟩ => (seq n.down).2⟩
  have heAll : ∀ n, F.map (Sigma.ι T n) ≫ eAll = (seq n.down).2 := fun n =>
    hcT.fac _ ⟨n⟩
  have hd : F.map d ≫ eAll = 0 := (isColimitOfPreserves F (coproductIsCoproduct T)).hom_ext
    fun ⟨⟨k⟩⟩ => by
      change F.map (Sigma.ι T ⟨k⟩) ≫ F.map d ≫ eAll = _ ≫ 0
      rw [← F.map_comp_assoc, comp_zero]
      have : Sigma.ι T ⟨k⟩ ≫ d = Sigma.ι T ⟨k⟩ - t k ≫ Sigma.ι T ⟨k + 1⟩ := Sigma.ι_desc _ _
      rw [this, F.map_sub, Preadditive.sub_comp, F.map_comp, assoc, heAll, heAll, sub_eq_zero]
      exact (hs (seq k)).symm
  obtain ⟨ε, hε⟩ : ∃ ε : F.obj Z ⟶ Y, eAll = F.map φ ≫ ε :=
    Triangle.yoneda_exact₂ _ (F.map_distinguished _ hZ) eAll hd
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
  -- bijectivity at the generators
  have hgens : ∀ (i : ι) (n : ℤ), bijectiveFrom F ε ((G i)⟦n⟧) := by
    intro i n
    have hX : factorsFiniteSums.{w} C ((G i)⟦n⟧) :=
      (factorsFiniteSums.{w} C).le_shift n _ (hG i)
    refine ⟨fun f f' hff => sub_eq_zero.1 ?_, fun k => ?_⟩
    · have hf : F.map (f - f') ≫ ε = 0 := by
        rw [F.map_sub, Preadditive.sub_comp, sub_eq_zero]; exact hff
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
      have hh : F.map h ≫ (seq N).2 = 0 := by
        rw [← heAll ⟨N⟩, hε, ← hf]
        simp
      rw [hφ N, ← assoc, show h ≫ t N = 0 from hskill (seq N) i n h hh, zero_comp]
    · refine ⟨Sigma.ι (fun a : I₀ => (G a.1)⟦a.2.1.down⟧) ⟨i, ⟨n⟩, equivShrink _ k⟩ ≫
        Sigma.ι T ⟨0⟩ ≫ φ, ?_⟩
      change F.map _ ≫ ε = k
      rw [F.map_comp, F.map_comp, assoc, assoc, ← hε, heAll]
      change F.map _ ≫ e₀ = k
      exact (hc₀.fac _ ⟨⟨i, ⟨n⟩, equivShrink _ k⟩⟩).trans ((equivShrink _).symm_apply_apply k)
  -- and so everywhere
  let P : ObjectProperty C := fun X => ∀ n : ℤ, bijectiveFrom F ε (X⟦n⟧)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX n =>
    (bijectiveFrom F ε).prop_of_iso ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : P.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun m => ⟨fun X hX n =>
        (bijectiveFrom F ε).prop_of_iso ((shiftFunctorAdd C m n).app X) (hX (m + n))⟩ }
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    bijectiveFrom_obj₂ ε (Triangle.shift_distinguished T hT n) (h₁ n)
      ((bijectiveFrom F ε).prop_of_iso ((shiftFunctorAdd C n 1).app T.obj₁) (h₁ _)) (h₃ n)
      ((bijectiveFrom F ε).prop_of_iso ((shiftFunctorAdd C n (-1)).app T.obj₃) (h₃ _))
  have : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, fun n => by
        have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
        exact ⟨fun f g _ => hz.eq_of_src f g,
          fun k => ⟨0, (F.map_isZero hz).eq_of_src _ _⟩⟩⟩ }
  have : ∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J) := fun J =>
    ⟨fun X ⟨p⟩ n => (bijectiveFrom_isClosedUnderColimitsOfShape ε (Discrete J)).colimitsOfShape_le
      _ ⟨⟨p.toColimitPresentation.map (shiftFunctor C n), fun j => p.prop_diag_obj j n⟩⟩⟩
  refine ⟨Z, ε, fun X => (bijectiveFrom F ε).prop_of_iso ((shiftFunctorZero C ℤ).app X) ?_⟩
  let U : ObjectProperty C := fun _ => True
  have : U.IsClosedUnderIsomorphisms := ⟨fun _ _ => trivial⟩
  have : U.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun _ => ⟨fun _ _ => trivial⟩ }
  have : U.IsTriangulatedClosed₂ := .mk' fun _ _ _ _ => trivial
  have : U.IsTriangulated := { exists_zero := ⟨0, isZero_zero C, trivial⟩ }
  have : ∀ J : Type w, U.IsClosedUnderColimitsOfShape (Discrete J) := fun _ =>
    ⟨fun _ _ => trivial⟩
  refine localizing_le G P (fun i n => hgens i n) X
    (le_localizing G hG U (fun _ => trivial) (fun Z _ hZ => hdetect Z hZ) X trivial) 0

/-- An exact coproduct preserving functor out of a compactly generated triangulated category
has a right adjoint. -/
theorem isLeftAdjoint_of_compact_generators (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) :
    F.IsLeftAdjoint := by
  choose Z ε hε using exists_corepresentation (F := F) G hG hdetect
  let e : ∀ X Y, (F.obj X ⟶ Y) ≃ (X ⟶ Z Y) := fun X Y => (Equiv.ofBijective _ (hε Y X)).symm
  exact (Adjunction.adjunctionOfEquivRight e fun X' X Y f g => by
    simp only [e, Equiv.symm_apply_eq]
    change _ = F.map (f ≫ (Equiv.ofBijective _ (hε Y X)).symm g) ≫ ε Y
    rw [F.map_comp, assoc]
    exact congrArg (F.map f ≫ ·)
      ((Equiv.ofBijective _ (hε Y X)).apply_symm_apply g).symm).isLeftAdjoint

end CategoryTheory.Triangulated
