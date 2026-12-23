import Canon.Lemmas.CategoryTheory.Triangulated.CoherentCompletion

/-!
# Coherent parts given by representatives

Let `F : T ⥤ D` be exact and let a triangulated class `K` of compact objects of `T` consist of the
objects isomorphic to those of a family `J a`, with images `s a`, between which `F` is bijective
on morphisms. If the family `s` is small up to isomorphism and has the properties of coherent
objects for a t-structure on `D`, and `K` detects zero objects, then the objects of the family with
connective image make `K` a coherent part in the sense of
`CategoryTheory.Triangulated.IsCoherentPart`.

## Main results

* `CategoryTheory.Triangulated.bijective_map_of_representatives`;
* `CategoryTheory.Triangulated.exists_shift_iso_of_representatives`;
* `CategoryTheory.Triangulated.isCoherentPart_of_representatives`.
-/

universe w v v' v'' u u'

namespace CategoryTheory.Triangulated

open Limits Pretriangulated

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : T ⥤ D} {K : ObjectProperty T} [K.IsClosedUnderIsomorphisms]
  {α : Type*} {J : α → T} {s : α → D} (c : ∀ a, F.obj (J a) ≅ s a)
  (hrep : ∀ X, K X → ∃ a, Nonempty (J a ≅ X)) (hJ : ∀ a, K (J a))
  (hbij : ∀ a b, Function.Bijective (F.map : (J a ⟶ J b) → _))

include hrep hbij in
omit [Preadditive T] [HasShift T ℤ] [HasZeroObject T] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [K.IsClosedUnderIsomorphisms] in
/-- A functor bijective on morphisms between representatives is so on the class. -/
theorem bijective_map_of_representatives {X Y : T} (hX : K X) (hY : K Y) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  obtain ⟨a, ⟨ea⟩⟩ := hrep X hX
  obtain ⟨b, ⟨eb⟩⟩ := hrep Y hY
  refine ⟨fun f f' hf => ?_, fun f => ?_⟩
  · refine (cancel_epi ea.hom).1 ((cancel_mono eb.inv).1 ((hbij a b).1 ?_))
    simp only [Functor.map_comp, hf]
  · obtain ⟨d, hd⟩ := (hbij a b).2 (F.map ea.hom ≫ f ≫ F.map eb.inv)
    refine ⟨ea.inv ≫ d ≫ eb.hom, ?_⟩
    rw [Functor.map_comp, Functor.map_comp, hd]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]

variable {ι : Type w} (g : ι → α) (hg : ∀ a, ∃ i, Nonempty (s (g i) ≅ s a)) (t : TStructure D)
  (hbdd : ∀ a, ∃ l m : ℤ, t.ge l (s a) ∧ t.le m (s a))

include c hrep hJ hbij hg hbdd in
omit [Preadditive T] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [K.IsClosedUnderIsomorphisms] in
/-- Every object of the class is a shift of a representative with connective image. -/
theorem exists_shift_iso_of_representatives [F.CommShift ℤ] [K.IsStableUnderShift ℤ] {X : T}
    (hX : K X) :
    ∃ (i : {i : ι // t.le 0 (s (g i))}) (n : ℤ), Nonempty ((J (g i.1))⟦n⟧ ≅ X) := by
  obtain ⟨a, ⟨e⟩⟩ := hrep X hX
  obtain ⟨-, m, -, hm⟩ := hbdd a
  obtain ⟨b, ⟨e'⟩⟩ := hrep (X⟦m⟧) (K.le_shift m _ hX)
  obtain ⟨i, ⟨e''⟩⟩ := hg b
  let f : F.obj (J (g i)) ≅ F.obj (X⟦m⟧) := c _ ≪≫ e'' ≪≫ (c b).symm ≪≫ F.mapIso e'
  obtain ⟨p, hp⟩ :=
    (bijective_map_of_representatives hrep hbij (hJ (g i)) (K.le_shift m _ hX)).2 f.hom
  obtain ⟨q, hq⟩ :=
    (bijective_map_of_representatives hrep hbij (K.le_shift m _ hX) (hJ (g i))).2 f.inv
  have hle : t.le 0 (s (g i)) :=
    (t.le 0).prop_of_iso ((shiftFunctor D m).mapIso ((c a).symm ≪≫ F.mapIso e) ≪≫
      ((F.commShiftIso m).app X).symm ≪≫ f.symm ≪≫ c _) (t.le_shift m m 0 (by omega) _ hm)
  exact ⟨⟨i, hle⟩, -m, ⟨(shiftFunctor T (-m)).mapIso
    ⟨p, q, (bijective_map_of_representatives hrep hbij (hJ _) (hJ _)).1
        (by rw [F.map_comp, hp, hq, F.map_id]; exact f.hom_inv_id),
      (bijective_map_of_representatives hrep hbij (K.le_shift m _ hX) (K.le_shift m _ hX)).1
        (by rw [F.map_comp, hp, hq, F.map_id]; exact f.inv_hom_id)⟩ ≪≫
      (shiftFunctorCompIsoId T m (-m) (by omega)).app X⟩⟩

variable [HasCoproducts.{w} T] [HasCoproducts.{w} D] [K.IsTriangulated] [F.CommShift ℤ]
  [F.IsTriangulated] {β : Type*} (h : β → D ⥤ AddCommGrpCat.{v''})

include c hrep hJ hbij hg hbdd in
/-- Representatives with the properties of coherent objects make a coherent part. -/
theorem isCoherentPart_of_representatives (hK : K ≤ CompactThick.factorsFiniteSums.{w} T)
    (hdet : ∀ Y, (∀ X, K X → ∀ f : X ⟶ Y, f = 0) → IsZero Y)
    (hle : ∀ Y, t.le 0 Y ↔ ∀ b (n : ℤ), 0 < n → IsZero ((h b).obj (Y⟦n⟧)))
    (hge : ∀ Y, t.ge 0 Y ↔ ∀ b (n : ℤ), n < 0 → IsZero ((h b).obj (Y⟦n⟧)))
    (hsupp : ∀ b (I : Type w) (Y : I → D) (x : (h b).obj (∐ Y)),
      ∃ E : Finset I, x = ∑ i ∈ E, (h b).map (CompactLocalizing.proj Y i ≫ Sigma.ι Y i) x)
    (htrunc : ∀ a (n : ℤ), ∃ (a₁ a₂ : α) (p : s a₁ ⟶ s a) (q : s a ⟶ s a₂)
      (r : s a₂ ⟶ (s a₁)⟦(1 : ℤ)⟧), Triangle.mk p q r ∈ distTriang D ∧ t.le n (s a₁) ∧
        t.ge (n + 1) (s a₂))
    (hfin : ∀ a, t.le 0 (s a) → t.ge 0 (s a) →
      ∃ E : Finset (Σ b, (h b).obj (s a)), ∀ Y, t.le 0 Y → t.ge 0 Y →
        ∀ f : s a ⟶ Y, (∀ p ∈ E, (h p.1).map f p.2 = 0) → f = 0)
    (hsurj : ∀ Y (m : ℤ), t.ge m Y → ∀ b (y : (h b).obj Y),
      ∃ (a : α) (f : s a ⟶ Y) (z : (h b).obj (s a)), (h b).map f z = y) :
    IsCoherentPart.{w} (fun i : {i : ι // t.le 0 (s (g i))} => J (g i.1)) K F t h := by
  have hbijK : ∀ X Y, K X → K Y → Function.Bijective (F.map : (X ⟶ Y) → _) := fun X Y =>
    bijective_map_of_representatives hrep hbij
  refine ⟨hK, fun i => hJ _, fun i => (t.le 0).prop_of_iso (c _).symm i.2, fun X hX h₁ => ?_,
    fun Y hY => hdet Y fun X hX f => ?_, fun X hX n => ?_, fun X hX => ?_, hbijK, hle, hge, hsupp,
    fun X hX h₁ h₂ => ?_, fun Y m hY b y => ?_⟩
  · obtain ⟨a, ⟨e⟩⟩ := hrep X hX
    obtain ⟨i, ⟨e'⟩⟩ := hg a
    let f : F.obj (J (g i)) ≅ F.obj X := c _ ≪≫ e' ≪≫ (c a).symm ≪≫ F.mapIso e
    obtain ⟨p, hp⟩ := (hbijK _ X (hJ (g i)) hX).2 f.hom
    obtain ⟨q, hq⟩ := (hbijK X _ hX (hJ (g i))).2 f.inv
    exact ⟨⟨i, (t.le 0).prop_of_iso (f.symm ≪≫ c _) h₁⟩, ⟨⟨p, q,
      (hbijK _ _ (hJ _) (hJ _)).1 (by rw [F.map_comp, hp, hq, F.map_id]; exact f.hom_inv_id),
      (hbijK _ _ hX hX).1 (by rw [F.map_comp, hp, hq, F.map_id]; exact f.inv_hom_id)⟩⟩⟩
  · obtain ⟨i, n, ⟨e⟩⟩ := exists_shift_iso_of_representatives c hrep hJ hbij g hg t hbdd hX
    exact (cancel_epi e.hom).1 ((hY i n _).trans comp_zero.symm)
  · obtain ⟨a, ⟨e⟩⟩ := hrep X hX
    obtain ⟨a₁, a₂, p', q', r', htri, h₁, h₂⟩ := htrunc a n
    obtain ⟨p, hp⟩ := (hbijK _ X (hJ a₁) hX).2 ((c a₁).hom ≫ p' ≫ (c a).inv ≫ F.map e.hom)
    obtain ⟨B, q, r, hpq⟩ := distinguished_cocone_triangle p
    refine ⟨_, B, p, q, r, hpq, hJ a₁, K.ext_of_isTriangulatedClosed₃ _ hpq (hJ a₁) hX,
      (t.le n).prop_of_iso (c a₁).symm h₁, (t.ge (n + 1)).prop_of_iso ?_ h₂⟩
    refine Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ htri (F.map_distinguished _ hpq)
      (c a₁).symm ((c a).symm ≪≫ F.mapIso e) ?_)
    change p' ≫ (c a).inv ≫ F.map e.hom = (c a₁).inv ≫ F.map p
    rw [hp, (c a₁).inv_hom_id_assoc]
  · obtain ⟨a, ⟨e⟩⟩ := hrep X hX
    obtain ⟨l, m, h₁, h₂⟩ := hbdd a
    exact ⟨l, m, (t.ge l).prop_of_iso ((c a).symm ≪≫ F.mapIso e) h₁,
      (t.le m).prop_of_iso ((c a).symm ≪≫ F.mapIso e) h₂⟩
  · obtain ⟨a, ⟨e⟩⟩ := hrep X hX
    let f : F.obj X ≅ s a := (F.mapIso e).symm ≪≫ c a
    obtain ⟨E, hE⟩ := hfin a ((t.le 0).prop_of_iso f h₁) ((t.ge 0).prop_of_iso f h₂)
    classical
    refine ⟨E.image fun p => ⟨p.1, (h p.1).map f.inv p.2⟩, fun Y hY₁ hY₂ k hk => ?_⟩
    refine (cancel_epi f.inv).1 ((hE Y hY₁ hY₂ (f.inv ≫ k) fun p hp => ?_).trans comp_zero.symm)
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
    exact hk _ (Finset.mem_image_of_mem (fun p : Σ b, (h b).obj (s a) =>
      (⟨p.1, (h p.1).map f.inv p.2⟩ : Σ b, (h b).obj (F.obj X))) hp)
  · obtain ⟨a, f, z, hz⟩ := hsurj Y m hY b y
    refine ⟨_, (c a).hom ≫ f, (h b).map (c a).inv z, hJ a, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, (c a).inv_hom_id_assoc, hz]

end CategoryTheory.Triangulated
