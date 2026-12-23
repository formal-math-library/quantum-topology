/-
Whiskering by a labelled 1-morphism detects automorphisms of the identity.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Conjugation
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Whisker
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.Lemmas.FusionFieldTheory.FunctorScalars
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct

/-!
# Whiskering by a labelled 1-morphism detects automorphisms of the identity

Composition along an object is only known to be a functor on the 3-morphisms. As it carries the
double of the identity of `M` to the double of the identity of a composite `M ⊠ N`, it still
detects the automorphisms of the identity of `M`.

* `FusionFieldTheory.Colour.eq_id_of_functor_map_eq_id`: functors with the values of the product
  with the identity of `N` detect automorphisms of the identity.
* `FusionFieldTheory.Colour.exists_witness_detects`: the statement, at a witness of a composite.
-/

universe w

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace TensorCat

namespace FusionFieldTheory.Colour

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {B C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k B C}
  {N : FinBimodCat k C D} {Q : FinBimodCat k B D}

omit [PerfectField k] in
/-- An automorphism that a composite with two equivalences detects is detected before them. -/
theorem eq_id_of_equivalences {E₁ H₁ H₃ E₃ : Type*} [Category E₁] [Category H₁] [Category H₃]
    [Category E₃] (T₁ : E₁ ⥤ H₁) [T₁.IsEquivalence] (W : H₁ ⥤ H₃) (T₃ : E₃ ⥤ H₃)
    [T₃.IsEquivalence] {o : E₁} {p : H₁} (i : T₁.obj o ≅ p)
    (h : ∀ x : o ≅ o, (T₁ ⋙ W ⋙ T₃.inv).map x.hom = 𝟙 _ → x.hom = 𝟙 o) (α : p ≅ p)
    (hα : W.map α.hom = 𝟙 _) : α.hom = 𝟙 p := by
  have hc : (T₁ ⋙ W ⋙ T₃.inv).map (T₁.preimageIso (i ≪≫ α ≪≫ i.symm)).hom = 𝟙 _ := by
    simp only [Functor.comp_map, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.symm_hom, Functor.map_comp, hα, Category.id_comp]
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  have := congrArg T₁.map (h _ hc)
  simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    CategoryTheory.Functor.map_id] at this
  simpa using congrArg (fun f => i.inv ≫ f ≫ i.hom) this

omit [PerfectField k] in
/-- A functor that acts as the product with the identity of `N` on objects detects the
automorphisms of the identity of `M`. -/
theorem eq_id_of_functor_map_eq_id (c : FinBimodCat.Composite M N Q)
    [HasBinaryBiproducts (M ⟶ M)] [HasZeroObject (M ⟶ M)]
    (hdiv : ∀ a : 𝟙 M ⟶ 𝟙 M, a ≠ 0 → IsIso a)
    (hne : 𝟙 (c.endProd (𝟙 M) (𝟙 N)) ≠ 0)
    (hcomm : ∀ a b : c.endProd (𝟙 M) (𝟙 N) ⟶ c.endProd (𝟙 M) (𝟙 N), a ≫ b = b ≫ a)
    (G : (M ⟶ M) ⥤ (Q ⟶ Q)) (hG : ∀ F : M ⟶ M, Nonempty (G.obj F ≅ c.endProd F (𝟙 N)))
    {x : 𝟙 M ⟶ 𝟙 M} [IsIso x] (hc : G.map x = 𝟙 _) : x = 𝟙 _ := by
  -- the zero endomorphism and the double
  let o : M ⟶ M := 𝟙 M
  obtain ⟨eo⟩ := hG o
  have h0 : G.map (0 : o ⟶ o) = 0 := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := M ⟶ M)
    obtain ⟨eZ⟩ := hG Z
    have hz : IsZero (c.endProd Z (𝟙 N)) := by
      rw [IsZero.iff_id_eq_zero, ← c.endProdMap_id, hZ.eq_of_src (𝟙 Z) ((0 : k) • 𝟙 Z),
        c.endProdMap_smul_left, zero_smul]
    rw [show (0 : o ⟶ o) = (0 : o ⟶ Z) ≫ (0 : Z ⟶ o) from zero_comp.symm, G.map_comp,
      (hz.of_iso eZ).eq_of_tgt (G.map (0 : o ⟶ Z)) 0, zero_comp]
  let β := BinaryBiproduct.bicone o o
  have hβ : β.fst ≫ β.inl + β.snd ≫ β.inr = 𝟙 β.pt :=
    biprod.total
  obtain ⟨eS⟩ := hG β.pt
  have hE := fun {F F' F'' : M ⟶ M} (x : F ⟶ F') (y : F' ⟶ F'') =>
    (c.endProdMap_comp x y (𝟙 (𝟙 N)) (𝟙 (𝟙 N))).symm.trans
      (by rw [Category.id_comp])
  have hE0 : c.endProdMap (0 : o ⟶ o) (𝟙 (𝟙 N)) = 0 := by
    simpa using c.endProdMap_smul_left (0 : k) (0 : o ⟶ o) (𝟙 (𝟙 N))
  refine Functor.eq_id_of_map_eq_id_of_split G (i := ![β.inl, β.inr]) (p := ![β.fst, β.snd])
    (j := fun a => eo.hom ≫ c.endProdMap (![β.inl, β.inr] a) (𝟙 (𝟙 N)) ≫ eS.inv)
    (r := fun a => eS.hom ≫ c.endProdMap (![β.fst, β.snd] a) (𝟙 (𝟙 N)) ≫ eo.inv)
    ?_ ?_ ?_ h0 ?_ ?_ hdiv hc
  · intro a a'
    fin_cases a <;> fin_cases a' <;> simp
  · intro a a'
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hE]
    fin_cases a <;> fin_cases a' <;> simp [hE0, c.endProdMap_id]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hE, ← Preadditive.comp_add,
      ← Preadditive.add_comp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← c.endProdMap_add_left, hβ, c.endProdMap_id, Category.id_comp, Iso.hom_inv_id]
  · intro h
    exact hne (by simpa using congrArg (fun f => eo.inv ≫ f ≫ eo.hom) h)
  · intro x y
    have := hcomm (eo.inv ≫ x ≫ eo.hom) (eo.inv ≫ y ≫ eo.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi] at this
    exact (cancel_mono eo.hom).1 (by simpa using this)


omit [PerfectField k] in
/-- Whiskering takes the first side of an arrow of witnesses to the long side when the second side
is carried to the identity, up to the given identifications. -/
theorem nonempty_whisker_iso {X : NUpleSimplicialSpace.{w} 3} (hX : IsCompleteNFoldSegal X)
    {p q r : X.Obj} {t : (X.compSpace p q r).Obj} {Y₁ : hoCat _} {Y₃ : hoCat _}
    {n : (X.homSpace q r).Obj} {i : ((X.homSpace q r).homSpace n n).Obj}
    (u : ((X.compSpace p q r).homSpace t t).Obj)
    (e₁ : Nonempty (Y₁ ≅ hoCat.mk (objMap (homSpaceMap (X.compFirst p q r) t t) u)))
    (b : ((X.homSpace q r).homSpace (objMap (X.compSecond p q r) t) n).Obj)
    [IsIso (hoCat.homMk b)]
    (hi : IsEquivalentObj ((X.homSpace q r).homSpace n n) i ((X.homSpace q r).idHom n))
    (s₂ : TCPresentation.IsCommutingSquare (X.homSpace q r)
      (objMap (homSpaceMap (X.compSecond p q r) t t) u) b b i)
    (e₃ : Nonempty (Y₃ ≅ hoCat.mk (objMap (homSpaceMap (X.compComposite p q r) t t) u))) :
    Nonempty ((whisker hX p q r t).obj Y₁ ≅ Y₃) := by
  have hu : hoCat.homMk (objMap (homSpaceMap (X.compSecond p q r) t t) u) =
      hoCat.homMk ((X.homSpace q r).idHom (objMap (X.compSecond p q r) t)) := by
    rw [hoCat.homMk_idHom, ← cancel_mono (hoCat.homMk b), Category.id_comp,
      hoCat_homMk_comp_eq_of_isCommutingSquare s₂, hoCat.homMk_eq_of_isEquivalentObj hi,
      hoCat.homMk_idHom, Category.comp_id]
  obtain ⟨j⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj
    (isEquivalentObj_of_homMk_eq (isCompleteNFoldSegal_homSpace hX q r) hu)
  exact ⟨(whisker hX p q r t).mapIso e₁.some ≪≫ whiskerIso hX p q r t (hoCat.mk u) j ≪≫
    e₃.some.symm⟩

/-- **Whiskering detects automorphisms.** For a composite `c` presenting `Q` as `M ⊠ N`, if the
identity of `M` has a division ring of endomorphisms and that of `Q` commuting ones, some witness
`t` of the composite has this property: an automorphism of its identity with trivial second and
long sides is trivial. So whiskering by `N` is injective on automorphisms of the identity. -/
theorem exists_witness_detects (c : FinBimodCat.Composite M N Q)
    [HasBinaryBiproducts (M ⟶ M)] [HasZeroObject (M ⟶ M)]
    (hdiv : ∀ a : 𝟙 M ⟶ 𝟙 M, a ≠ 0 → IsIso a)
    (hne : 𝟙 (c.endProd (𝟙 M) (𝟙 N)) ≠ 0)
    (hcomm : ∀ a b : c.endProd (𝟙 M) (𝟙 N) ⟶ c.endProd (𝟙 M) (𝟙 N), a ≫ b = b ≫ a) :
    ∃ t : ((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).Obj,
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj B) (P.obj C))
        (objMap ((A.obj (1 : ℕ)).compFirst _ _ _) t) (P.one M) ∧
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D))
        (objMap ((A.obj (1 : ℕ)).compSecond _ _ _) t) (P.one N) ∧
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj B) (P.obj D))
        (objMap ((A.obj (1 : ℕ)).compComposite _ _ _) t) (P.one Q) ∧
      ∀ γ : (hoCat.mk (((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).idHom t) :
          hoCat (((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).homSpace t t)) ≅
          hoCat.mk (((A.obj (1 : ℕ)).compSpace (P.obj B) (P.obj C) (P.obj D)).idHom t),
        (hoCat.map (homSpaceMap ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D)) t
            t)).map γ.hom = 𝟙 _ →
        (hoCat.map (homSpaceMap ((A.obj (1 : ℕ)).compComposite (P.obj B) (P.obj C) (P.obj D)) t
            t)).map γ.hom = 𝟙 _ →
          γ.hom = 𝟙 _ := by
  obtain ⟨t, ⟨a, b, d, hinv, hnat⟩, -⟩ := P.composition B C D
  let τ : Σ (M : FinBimodCat k B C) (N : FinBimodCat k C D) (Q : FinBimodCat k B D),
      FinBimodCat.Composite M N Q := ⟨M, N, Q, c⟩
  have h₁ := isCompleteNFoldSegal_oneHom P B C
  have h₂ := isCompleteNFoldSegal_oneHom P C D
  have h₃ := isCompleteNFoldSegal_oneHom P B D
  obtain ⟨ha, hb, hd⟩ := hinv τ
  have := isIso_hoCat_homMk_of_isInvertibleArrow ha
  have := isIso_hoCat_homMk_of_isInvertibleArrow hb
  have := isIso_hoCat_homMk_of_isInvertibleArrow hd
  have equiv : ∀ {n : ℕ} {V : NUpleSimplicialSpace.{w} (n + 1)} {g g' : V.Obj}
      {u : (V.homSpace g g').Obj},
      TCPresentation.IsInvertibleArrow V u → IsEquivalentObj V g g' := by
    intro n V g g' u hu
    obtain ⟨v, ⟨s, k1, k2, k3⟩, ⟨s', k1', k2', k3'⟩⟩ := hu
    exact ⟨Quot.mk _ u, Quot.mk _ v, ⟨s, Quot.sound k1, Quot.sound k2, Quot.sound k3⟩,
      ⟨s', Quot.sound k1', Quot.sound k2', Quot.sound k3'⟩⟩
  refine ⟨t τ, equiv ha, equiv hb, equiv hd, fun γ g₂ g₃ => ?_⟩
  obtain ⟨Θ₁, hΘ₁, hΘ₁'⟩ := exists_conjugation h₁ (a τ)
  obtain ⟨Θ₃, hΘ₃, hΘ₃'⟩ := exists_conjugation h₃ (d τ)
  -- whiskering read on the labels
  let T₁ := threeFunctor P M M ⋙ Θ₁
  let T₃ := threeFunctor P Q Q ⋙ Θ₃
  have := isEquivalence_threeFunctor P M M
  have := isEquivalence_threeFunctor P Q Q
  let G : (M ⟶ M) ⥤ (Q ⟶ Q) :=
    T₁ ⋙ whisker P.complete (P.obj B) (P.obj C) (P.obj D) (t τ) ⋙ T₃.inv
  have hG : ∀ F : M ⟶ M, Nonempty (G.obj F ≅ c.endProd F (𝟙 N)) := fun F => by
    obtain ⟨u, s₁, s₂, s₃⟩ := hnat (τ := τ) (τ' := τ)
      ⟨(F, 𝟙 N, c.endProd F (𝟙 N)), c.exists_endProd F (𝟙 N) |>.choose_spec⟩
    obtain ⟨i⟩ := nonempty_whisker_iso P.complete u (hΘ₁' _ (P.two F)
      (hoCat_homMk_comp_eq_of_isCommutingSquare s₁)) (b τ) (P.two_id N) s₂
      (hΘ₃' _ (P.two (c.endProd F (𝟙 N))) (hoCat_homMk_comp_eq_of_isCommutingSquare s₃))
    exact ⟨T₃.inv.mapIso i ≪≫ (T₃.asEquivalence.unitIso.app _).symm⟩
  let o : M ⟶ M := 𝟙 M
  -- transfer to the given automorphism
  have hid : ∀ v, hoCat.homMk (objMap (homSpaceMap
      ((A.obj (1 : ℕ)).compFirst (P.obj B) (P.obj C) (P.obj D)) (t τ) (t τ)) v) = 𝟙 _ →
      Nonempty (T₁.obj o ≅ hoCat.mk
        (objMap (homSpaceMap ((A.obj (1 : ℕ)).compFirst _ _ _) (t τ) (t τ)) v)) :=
    fun v hv => hΘ₁' _ (P.two o) (by
      rw [hv, Category.id_comp, hoCat.homMk_eq_of_isEquivalentObj (P.two_id M),
        hoCat.homMk_idHom, Category.comp_id])
  obtain ⟨i⟩ := hid _ (by rw [objMap_homSpaceMap_idHom, hoCat.homMk_idHom])
  obtain ⟨j⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (isEquivalentObj_of_homMk_eq h₂
    (show hoCat.homMk (objMap (homSpaceMap
      ((A.obj (1 : ℕ)).compSecond (P.obj B) (P.obj C) (P.obj D)) (t τ) (t τ))
        (((A.obj (1 : ℕ)).compSpace _ _ _).idHom (t τ))) = _ from
      congrArg hoCat.homMk (objMap_homSpaceMap_idHom _ _)))
  refine eq_id_of_map_eq_id P.complete _ _ _ j
    (eq_id_of_equivalences T₁ (whisker P.complete _ _ _ (t τ)) T₃ i fun x hx => ?_) γ g₂ g₃
  exact eq_id_of_functor_map_eq_id c hdiv hne hcomm G hG hx

end FusionFieldTheory.Colour
