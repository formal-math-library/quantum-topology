/-
The coherence of the composites of bounded complexes of 1-morphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.BoundedComplexes.Summands

/-!
# The coherence of the composites of complexes

The associator of the composites of bounded complexes satisfies the pentagon law, as it does on the
summands.
-/

open CategoryTheory Limits HomologicalComplex Bicategory FoamCat

noncomputable section

universe w v u

namespace ComplementaryLemmas.BoundedComplexes

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c d e : B}

omit [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] in
/-- Composition with a 1-morphism on the right is additive. -/
theorem postcomposing_obj_additive (g : b ⟶ c) : ((postcomposing a b c).obj g).Additive :=
  ⟨fun {_ _ η θ} => LocallyPreadditive.add_whiskerRight η θ g⟩

/-- Maps out of a double composite agree if they agree on the summands. -/
theorem hom_ext₃ {K : BoundedHomComplex a b} {L : BoundedHomComplex b c} {M : BoundedHomComplex c d}
    {n : ℤ} {T : a ⟶ d} {s t : (hcompComplex (hcompComplex K L) M).1.X n ⟶ T}
    (h : ∀ i j l p (hp : i + j = p) (hn : p + l = n),
      hcompComplexι K L i j p hp ▷ M.1.X l ≫ hcompComplexι (hcompComplex K L) M p l n hn ≫ s =
        hcompComplexι K L i j p hp ▷ M.1.X l ≫
          hcompComplexι (hcompComplex K L) M p l n hn ≫ t) : s = t :=
  hcompComplex_hom_ext fun p l hn =>
    have := postcomposing_obj_additive (a := a) (M.1.X l)
    map_hom_ext ((postcomposing a c d).obj (M.1.X l)) fun i j hp => h i j l p hp hn

/-- Maps out of a triple composite agree if they agree on the summands. -/
theorem hom_ext₄ {K : BoundedHomComplex a b} {L : BoundedHomComplex b c} {M : BoundedHomComplex c d}
    {N : BoundedHomComplex d e} {n : ℤ} {T : a ⟶ e}
    {s t : (hcompComplex (hcompComplex (hcompComplex K L) M) N).1.X n ⟶ T}
    (h : ∀ i j l m p r (hp : i + j = p) (hr : p + l = r) (hn : r + m = n),
      hcompComplexι K L i j p hp ▷ M.1.X l ▷ N.1.X m ≫
          hcompComplexι (hcompComplex K L) M p l r hr ▷ N.1.X m ≫
            hcompComplexι (hcompComplex (hcompComplex K L) M) N r m n hn ≫ s =
        hcompComplexι K L i j p hp ▷ M.1.X l ▷ N.1.X m ≫
          hcompComplexι (hcompComplex K L) M p l r hr ▷ N.1.X m ≫
            hcompComplexι (hcompComplex (hcompComplex K L) M) N r m n hn ≫ t) : s = t :=
  hom_ext₃ fun p l m r hr hn =>
    have := postcomposing_obj_additive (a := a) (M.1.X l)
    have := postcomposing_obj_additive (a := a) (N.1.X m)
    map_hom_ext ((postcomposing a c d).obj (M.1.X l) ⋙ (postcomposing a d e).obj (N.1.X m))
      fun i j hp => h i j l m p r hp hr hn

/-- **The pentagon law** for the composites of bounded complexes. -/
theorem pentagon (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)
    (M : BoundedHomComplex c d) (N : BoundedHomComplex d e) :
    hcompComplexMap (L := N) (L' := N) (hcompComplexAssociator K L M).hom (𝟙 N.1) ≫
        (hcompComplexAssociator K (hcompComplex L M) N).hom ≫
          hcompComplexMap (K := K) (K' := K) (𝟙 K.1) (hcompComplexAssociator L M N).hom =
      (hcompComplexAssociator (hcompComplex K L) M N).hom ≫
        (hcompComplexAssociator K L (hcompComplex M N)).hom := by
  ext n : 1
  refine hom_ext₄ fun i j l m p r hp hr hn => ?_
  simp only [comp_f]
  calc _ = (hcompComplexι K L i j p hp ▷ M.1.X l ≫ hcompComplexι (hcompComplex K L) M p l r hr ≫
            (hcompComplexAssociator K L M).hom.f r) ▷ N.1.X m ≫
          hcompComplexι (hcompComplex K (hcompComplex L M)) N r m n hn ≫
            (hcompComplexAssociator K (hcompComplex L M) N).hom.f n ≫
              (hcompComplexMap (K := K) (K' := K) (𝟙 K.1)
                (hcompComplexAssociator L M N).hom).f n := by
        rw [ι_map_assoc]
        simp only [id_f, whiskerLeft_id, comp_whiskerRight, Category.assoc, Category.id_comp]
    _ = (α_ (K.1.X i) (L.1.X j) (M.1.X l)).hom ▷ N.1.X m ≫
          (K.1.X i ◁ hcompComplexι L M j l (j + l) rfl) ▷ N.1.X m ≫
            (α_ (K.1.X i) ((hcompComplex L M).1.X (j + l)) (N.1.X m)).hom ≫
              K.1.X i ◁ hcompComplexι (hcompComplex L M) N (j + l) m (j + l + m) rfl ≫
                hcompComplexι K (hcompComplex (hcompComplex L M) N) i (j + l + m) n (by omega) ≫
                  (hcompComplexMap (K := K) (K' := K) (𝟙 K.1)
                    (hcompComplexAssociator L M N).hom).f n := by
        rw [ι_associator K L M hp rfl hr]
        simp only [comp_whiskerRight, Category.assoc]
        rw [ι_associator_assoc K (hcompComplex L M) N (q := j + l + m) (by omega) rfl hn]
    _ = (α_ (K.1.X i) (L.1.X j) (M.1.X l)).hom ▷ N.1.X m ≫
          (α_ (K.1.X i) (L.1.X j ≫ M.1.X l) (N.1.X m)).hom ≫
            K.1.X i ◁ (hcompComplexι L M j l (j + l) rfl ▷ N.1.X m ≫
              hcompComplexι (hcompComplex L M) N (j + l) m (j + l + m) rfl ≫
                (hcompComplexAssociator L M N).hom.f (j + l + m)) ≫
                  hcompComplexι K (hcompComplex L (hcompComplex M N)) i (j + l + m) n
                    (by omega) := by
        rw [ι_map]
        simp only [id_f, id_whiskerRight, whiskerLeft_comp, Category.assoc, Category.id_comp,
          associator_naturality_middle_assoc]
    _ = (α_ (K.1.X i ≫ L.1.X j) (M.1.X l) (N.1.X m)).hom ≫
          (α_ (K.1.X i) (L.1.X j) (M.1.X l ≫ N.1.X m)).hom ≫
            K.1.X i ◁ L.1.X j ◁ hcompComplexι M N l m (l + m) rfl ≫
              K.1.X i ◁ hcompComplexι L (hcompComplex M N) j (l + m) (j + l + m) (by omega) ≫
                hcompComplexι K (hcompComplex L (hcompComplex M N)) i (j + l + m) n
                  (by omega) := by
        rw [ι_associator L M N (n := j + l + m) rfl rfl rfl]
        simp only [whiskerLeft_comp, Category.assoc, pentagon_assoc]
    _ = (α_ (K.1.X i ≫ L.1.X j) (M.1.X l) (N.1.X m)).hom ≫
          (K.1.X i ≫ L.1.X j) ◁ hcompComplexι M N l m (l + m) rfl ≫
            hcompComplexι K L i j p hp ▷ (hcompComplex M N).1.X (l + m) ≫
              hcompComplexι (hcompComplex K L) (hcompComplex M N) p (l + m) n (by omega) ≫
                (hcompComplexAssociator K L (hcompComplex M N)).hom.f n := by
        rw [ι_associator K L (hcompComplex M N) (q := j + l + m) hp (by omega) (by omega)]
        simp only [comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [whisker_exchange_assoc, ι_associator_assoc (hcompComplex K L) M N hr rfl hn,
          associator_naturality_left_assoc]

end ComplementaryLemmas.BoundedComplexes
