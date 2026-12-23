/-
Removing classes of morphisms from quasi-isomorphic marked categories.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Density
import Canon.Lemmas.CategoryTheory.Twisted.Replacement
import Canon.Lemmas.CategoryTheory.Twisted.Marked

/-!
# Quotients of marked categories

The classes of morphisms of a marked category give an ideal in its homology, which is respected by
quasi-isomorphisms. Let two marked categories be joined by quasi-isomorphisms. Then a subcategory
of the first one that is a complement of the ideal is quasi-isomorphic to the quotient of the second
one by the ideal.

## Main definitions

* `CategoryTheory.MarkedCategory.ideal`
* `CategoryTheory.MarkedCategory.IsComplement`, `CategoryTheory.MarkedCategory.IsQuotient`

## Main results

* `CategoryTheory.MarkedCategory.Joined.quasiIsomorphicOver_of_isComplement`
-/

universe u

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization DerivedExtension DGSymmetricMonoidalCategory
  FurtherNotions.OpenCategory StatementNotions.OpenModuli

section Closed

variable {R : Type*} [CommRing R] {C : Type*} [Category C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] {X Y Z : C} {f f' : X ⟶ Y} {g : Y ⟶ Z}

theorem ChainDGCategory.closed_comp (hf : d X Y f = 0) (hg : d Y Z g = 0) : d X Z (f ≫ g) = 0 :=
  (closed C).comp_mem f g hf hg

theorem _root_.StatementNotions.OpenModuli.AreHomologous.comp_closed
    (h : AreHomologous (R := R) f f') (hg : d Y Z g = 0) :
    AreHomologous (R := R) (f ≫ g) (f' ≫ g) :=
  mem_of_closed (S := (LinearMap.range (d X Z)).comap (Linear.leftComp R Z f -
    Linear.leftComp R Z f')) (fun _ _ hn hg => h.comp_right hn hg) hg

end Closed

namespace MarkedCategory

variable {K : Type u} [Field K] {S : Type u} {o : S} {I : Type u} {A B : MarkedCategory K o I}
  {i : I} {s t : S} {V V' W W' : A.cat.carrier}

/-- The closed morphisms whose compositions with closed morphisms from and to marked objects lie in
the class `i`. -/
def residual (A : MarkedCategory K o I) (i : I) (V W : A.cat.carrier) : Set (V ⟶ W) :=
  {f | d V W f = 0 ∧ ∀ s t (a : A.obj s ⟶ V) (b : W ⟶ A.obj t), d _ _ a = 0 → d _ _ b = 0 →
    a ≫ f ≫ b ∈ A.part i s t}

theorem mem_part_of_areHomologous {f g : A.obj s ⟶ A.obj t} (h : AreHomologous (R := K) f g)
    (hg : g ∈ A.part i s t) : f ∈ A.part i s t := by
  obtain ⟨k, hk⟩ := h
  have := A.add_d_mem hg k
  rwa [hk, add_sub_cancel] at this

theorem mem_residual_of_areHomologous {f g : V ⟶ W} (h : AreHomologous (R := K) f g)
    (hf : d _ _ f = 0) (hg : g ∈ A.residual i V W) : f ∈ A.residual i V W :=
  ⟨hf, fun s t a b ha hb => mem_part_of_areHomologous (.comp_left ha (h.comp_closed hb))
    (hg.2 s t a b ha hb)⟩

theorem comp_mem_residual {a : V' ⟶ V} {f : V ⟶ W} {b : W ⟶ W'} (ha : d _ _ a = 0)
    (hb : d _ _ b = 0) (hf : f ∈ A.residual i V W) : a ≫ f ≫ b ∈ A.residual i V' W' := by
  refine ⟨closed_comp ha (closed_comp hf.1 hb), fun s t a' b' ha' hb' => ?_⟩
  have := hf.2 s t (a' ≫ a) (b ≫ b') (closed_comp ha' ha) (closed_comp hb hb')
  simpa only [Category.assoc] using this

theorem IsQuasiIsomorphism.mem_residual_iff
    {F : DGSymmetricMonoidalFunctor K A.cat.carrier B.cat.carrier} (hF : IsQuasiIsomorphism A B F)
    {f : V ⟶ W} (hf : d V W f = 0) :
    F.map f ∈ B.residual i (F.obj V) (F.obj W) ↔ f ∈ A.residual i V W := by
  obtain ⟨-, hF, e, he, h⟩ := hF
  have he' (s : S) := (closedDegZero_iso_inv _ (he s)).2
  have hc {V W : A.cat.carrier} {f : V ⟶ W} (hf : d _ _ f = 0) : d _ _ (F.map f) = 0 :=
    d_eq_zero_of_isHomologyIso (hF V W) hf
  refine ⟨fun h' => ⟨hf, fun s t a b ha hb =>
    (h i s t _ (closed_comp ha (closed_comp hf hb))).2 ?_⟩, fun h' => ⟨hc hf,
      fun s t a b ha hb => ?_⟩⟩
  · have := h'.2 s t ((e s).inv ≫ F.map a) (F.map b ≫ (e t).hom) (closed_comp (he' s) (hc ha))
      (closed_comp (hc hb) (he t).2)
    simpa only [Iso.homCongr_apply, F.map_comp, Category.assoc] using this
  · obtain ⟨a', ha', hk⟩ := (hF _ _).2.2 ((e s).hom ≫ a) (closed_comp (he s).2 ha)
    obtain ⟨b', hb', hk'⟩ := (hF _ _).2.2 (b ≫ (e t).inv) (closed_comp hb (he' t))
    refine mem_part_of_areHomologous ?_ ((h i s t _ (closed_comp ha' (closed_comp hf hb'))).1
      (h'.2 s t a' b' ha' hb'))
    have h₁ : AreHomologous (((e s).hom ≫ a) ≫ F.map f ≫ b ≫ (e t).inv)
        (F.map a' ≫ F.map f ≫ F.map b') :=
      (AreHomologous.comp_closed hk (closed_comp (hc hf) (closed_comp hb (he' t)))).trans
        (.comp_left (hc ha') (.comp_left (hc hf) hk'))
    have := AreHomologous.comp_left (he' s) (h₁.comp_closed (he t).2)
    simpa only [Iso.homCongr_apply, F.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id] using this

variable [Fintype I]

/-- The morphisms that are homologous to sums of closed morphisms `g i` whose compositions with
closed morphisms from and to marked objects lie in the class `i`. -/
def ideal (A : MarkedCategory K o I) (V W : A.cat.carrier) : Set (V ⟶ W) :=
  {f | ∃ g : I → (V ⟶ W), (∀ i, g i ∈ A.residual i V W) ∧ AreHomologous (R := K) f (∑ i, g i)}

theorem mem_ideal_of_areHomologous {f g : V ⟶ W} (h : AreHomologous (R := K) f g)
    (hg : g ∈ A.ideal V W) : f ∈ A.ideal V W := by
  obtain ⟨k, hk, hg⟩ := hg
  exact ⟨k, hk, h.trans hg⟩

theorem comp_mem_ideal {a : V' ⟶ V} {f : V ⟶ W} {b : W ⟶ W'} (ha : d _ _ a = 0)
    (hb : d _ _ b = 0) (hf : f ∈ A.ideal V W) : a ≫ f ≫ b ∈ A.ideal V' W' := by
  obtain ⟨g, hg, h⟩ := hf
  refine ⟨fun i => a ≫ g i ≫ b, fun i => comp_mem_residual ha hb (hg i), ?_⟩
  have := AreHomologous.comp_left ha (h.comp_closed hb)
  rwa [Preadditive.sum_comp, Preadditive.comp_sum] at this

theorem comp_mem_ideal_iff {a : V' ⟶ V} {f : V ⟶ W} {b : W ⟶ W'} [IsIso a] [IsIso b]
    (ha : closedDegZero _ a) (hb : closedDegZero _ b) :
    a ≫ f ≫ b ∈ A.ideal V' W' ↔ f ∈ A.ideal V W := by
  refine ⟨fun h => ?_, comp_mem_ideal ha.2 hb.2⟩
  have := comp_mem_ideal (closedDegZero_inv a ha).2 (closedDegZero_inv b hb).2 h
  simpa only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id, Category.comp_id] using this

theorem IsQuasiIsomorphism.mem_ideal_iff
    {F : DGSymmetricMonoidalFunctor K A.cat.carrier B.cat.carrier} (hF : IsQuasiIsomorphism A B F)
    {f : V ⟶ W} (hf : d V W f = 0) :
    F.map f ∈ B.ideal (F.obj V) (F.obj W) ↔ f ∈ A.ideal V W := by
  have hF' := hF.2.1 V W
  refine ⟨fun ⟨g, hg, h⟩ => ?_, fun ⟨g, hg, h⟩ => ⟨fun i => F.map (g i), fun i =>
    (hF.mem_residual_iff (hg i).1).2 (hg i), ?_⟩⟩
  · choose g' hg' hgg' using fun i => hF'.2.2 (g i) (hg i).1
    refine ⟨g', fun i => (hF.mem_residual_iff (hg' i)).1 (mem_residual_of_areHomologous
      (AreHomologous.symm (hgg' i)) (d_eq_zero_of_isHomologyIso hF' (hg' i)) (hg i)), hF'.2.1 _ ?_
        ?_⟩
    · rw [map_sub, hf, map_sum, Finset.sum_eq_zero fun i _ => hg' i, sub_zero]
    · rw [map_sub, map_sum, ← sub_add_sub_cancel _ (∑ i, g i), ← Finset.sum_sub_distrib]
      exact add_mem h (sum_mem fun i _ => hgg' i)
  · have := h.of_isHomologyIso hF'
    rwa [map_sum] at this

section Complement

variable {E : Type u} [Category.{u} E] [Preadditive E] [Linear K E] [ChainDGCategory K E]
  [DGSymmetricMonoidalCategory K E] {F : DGSymmetricMonoidalFunctor K E A.cat.carrier}

/-- The image of the functor is a complement of the ideal in homology. -/
def IsComplement (F : DGSymmetricMonoidalFunctor K E A.cat.carrier) : Prop :=
  ∀ V W, (∀ f, d V W f = 0 → F.map f ∈ A.ideal (F.obj V) (F.obj W) → f ∈ LinearMap.range (d V W)) ∧
    ∀ g, d (F.obj V) (F.obj W) g = 0 → ∃ f, d V W f = 0 ∧ g - F.map f ∈ A.ideal _ _

theorem IsComplement.comp (hF : IsComplement F)
    {G : DGSymmetricMonoidalFunctor K A.cat.carrier B.cat.carrier} (hG : IsQuasiIsomorphism A B G) :
    IsComplement (F.comp G) := fun V W => by
  have hF₀ {f : V ⟶ W} (hf : d _ _ f = 0) : d _ _ (F.map f) = 0 := by
    rw [← F.map_d, hf]
    exact map_zero (mapLinear F V W)
  refine ⟨fun f hf h => (hF V W).1 f hf ((hG.mem_ideal_iff (hF₀ hf)).1 h),
    fun (g : G.obj (F.obj V) ⟶ G.obj (F.obj W)) hg => ?_⟩
  obtain ⟨z, hz, hgz⟩ := (hG.2.1 (F.obj V) (F.obj W)).2.2 g hg
  obtain ⟨f, hf, h⟩ := (hF V W).2 z hz
  refine ⟨f, hf, mem_ideal_of_areHomologous ?_ ((hG.mem_ideal_iff (by
    rw [map_sub, hz, hF₀ hf, sub_zero])).2 h)⟩
  have : G.map (z - F.map f) = G.map z - G.map (F.map f) := map_sub (mapLinear G _ _) _ _
  show g - G.map (F.map f) - G.map (z - F.map f) ∈ LinearMap.range (d _ _)
  rw [this, sub_sub_sub_cancel_right]
  exact hgz

open PathSpan ObjectLift in
/-- The homotopy pullback of a complement along a quasi-isomorphism. -/
theorem IsComplement.snd [CharZero K] [∀ X Y, IsIso (F.μ X Y)] (hF : IsComplement F)
    {G : DGSymmetricMonoidalFunctor K B.cat.carrier A.cat.carrier} (hG : IsQuasiIsomorphism B A G) :
    have := hG.1
    IsComplement (PathSpan.snd F G) := fun P Q => by
  have hG' := hG.2.1 P.right.obj Q.right.obj
  have := P.left.isIso_hom
  have := Q.left.isIso_hom
  have := P.right.isIso_hom
  have := Q.right.isIso_hom
  have hP := closedDegZero_inv _ P.left.hom_mem
  have hQ := closedDegZero_inv _ Q.left.hom_mem
  have hl (x : P.left.obj ⟶ Q.left.obj) : image P.left Q.left x ∈ A.ideal _ _ ↔
      F.map x ∈ A.ideal _ _ := comp_mem_ideal_iff P.left.hom_mem hQ
  have hr (z : P.right.obj ⟶ Q.right.obj) (hz : d _ _ z = 0) :
      image P.right Q.right z ∈ A.ideal _ _ ↔ z ∈ B.ideal _ _ :=
    (comp_mem_ideal_iff P.right.hom_mem (closedDegZero_inv _ Q.right.hom_mem)).trans
      (hG.mem_ideal_iff hz)
  refine ⟨fun f hf h => ?_, fun (z : P.right.obj ⟶ Q.right.obj) (hz : d _ _ z = 0) => ?_⟩
  · obtain ⟨k, hk⟩ := exists_d_eq hf
    exact (isHomologyIso_leftHom hG').2.1 f hf ((hF _ _).1 _ (congrArg (leftHom P Q) hf)
      ((hl _).1 (mem_ideal_of_areHomologous (AreHomologous.symm ⟨k, hk⟩) ((hr _
        (congrArg (rightHom P Q) hf)).2 h))))
  · have hz' : d _ _ (image P.right Q.right z) = 0 := by rw [← image_d, hz, map_zero]
    obtain ⟨x, hx, h⟩ := (hF P.left.obj Q.left.obj).2 (inv P.left.hom ≫ image P.right Q.right z ≫
      Q.left.hom) (closed_comp hP.2 (closed_comp hz' Q.left.hom_mem.2))
    obtain ⟨y, hy, k, hk⟩ := (isHomologyIso_image (a := P.right) (b := Q.right) hG').2.2
      (image P.left Q.left x) (by rw [← image_d, hx, map_zero])
    refine ⟨segmentHom x y (-k), d_segmentHom hx hy (by rw [map_neg, hk, neg_sub]),
      (hr (z - y) (by rw [map_sub, hz, hy, sub_zero])).1 (mem_ideal_of_areHomologous ?_
        (comp_mem_ideal P.left.hom_mem.2 hQ.2 h))⟩
    have e : image P.left Q.left x = P.left.hom ≫ F.map x ≫ inv Q.left.hom := rfl
    exact ⟨k, by simp [hk, e]⟩

end Complement

section Quotient

variable {T : Type u} {op : T → T → T} {y : ObjectFamily K B.cat.carrier op} {D : Type u}
  [Category.{u} D] [Preadditive D] [Linear K D] [ChainDGCategory K D]
  [DGSymmetricMonoidalCategory K D] {G : DGSymmetricMonoidalFunctor K (ObjectFamily.Index y) D}
  {E : Type u} [Category.{u} E] [Preadditive E] [Linear K E] [ChainDGCategory K E]
  [DGSymmetricMonoidalCategory K E]

/-- The functor, which is defined on the morphisms between the objects of a family, is the quotient
by the ideal in homology. -/
def IsQuotient (G : DGSymmetricMonoidalFunctor K (ObjectFamily.Index y) D) : Prop :=
  ∀ s t, (∀ f, d s t f = 0 →
    (G.map f ∈ LinearMap.range (d (G.obj s) (G.obj t)) ↔ f ∈ B.ideal (y.obj s.val) (y.obj t.val))) ∧
      ∀ g, d (G.obj s) (G.obj t) g = 0 → ∃ f, d s t f = 0 ∧ g - G.map f ∈ LinearMap.range (d _ _)

/-- A complement of the ideal maps to the quotient by a quasi-isomorphism. -/
theorem IsQuotient.isQuasiFullyFaithful (hG : IsQuotient G)
    {F : DGSymmetricMonoidalFunctor K E B.cat.carrier} (hF : IsComplement F)
    {x : ObjectFamily K E op} {e : ∀ t, F.obj (x.obj t) ≅ y.obj t}
    (he : ∀ t, closedDegZero B.cat.carrier (e t).hom) :
    IsQuasiFullyFaithful ((ObjectFamily.map e he).comp G) := fun s t => by
  let M := ObjectFamily.map e he
  have he' (t : T) := closedDegZero_iso_inv _ (he t)
  have hc (f : x.obj s.val ⟶ x.obj t.val) : ObjectFamily.mapHom e s.val t.val f ∈
      B.ideal (y.obj s.val) (y.obj t.val) ↔ F.map f ∈ B.ideal _ _ :=
    comp_mem_ideal_iff (he' s.val) (he t.val)
  have hd {f : s ⟶ t} (hf : d s t f = 0) : d _ _ (M.map f) = 0 := by
    rw [← M.map_d, hf]
    exact map_zero (ObjectFamily.mapHom e s.val t.val)
  refine ⟨LinearMap.ext (M.comp G).map_d, fun f hf h => (hF _ _).1 f hf ((hc f).1
    (((hG _ _).1 _ (hd hf)).1 h)), fun (g : G.obj (M.obj s) ⟶ G.obj (M.obj t)) hg => ?_⟩
  obtain ⟨f', hf', h⟩ := (hG _ _).2 g hg
  let f₁ : y.obj s.val ⟶ y.obj t.val := f'
  obtain ⟨f, hf, h'⟩ := (hF (x.obj s.val) (x.obj t.val)).2 ((e s.val).hom ≫ f₁ ≫ (e t.val).inv)
    (closed_comp (he _).2 (closed_comp hf' (he' _).2))
  have h₃ : f' - M.map f ∈ B.ideal (y.obj s.val) (y.obj t.val) := by
    have := comp_mem_ideal (he' s.val).2 (he t.val).2 h'
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at this
    exact this
  have h₄ := add_mem h (((hG _ _).1 _ (by rw [map_sub, hf', hd hf, sub_zero])).2 h₃)
  have h₅ : G.map (f' - M.map f) = G.map f' - G.map (M.map f) := map_sub (mapLinear G _ _) _ _
  rw [h₅, sub_add_sub_cancel] at h₄
  exact ⟨f, hf, h₄⟩

/-- **Removing the ideal.** Let two marked categories be joined by quasi-isomorphisms. A category
whose objects are the unions of copies of one object, and whose image in the first of them is a
complement of the ideal, is quasi-isomorphic to the quotient of the second one by the ideal, by
functors that respect the corresponding objects. -/
theorem Joined.quasiIsomorphicOver_of_isComplement [CharZero K] (h : Joined A B) {c : S}
    {F : DGSymmetricMonoidalFunctor K E A.cat.carrier} [∀ X Y, IsIso (F.μ X Y)]
    (hF : IsComplement F) {u x : E} (hu : IsSelfUnit (R := K) u)
    (hFu : ClosedIso (F.obj u) (A.obj o)) (hFx : ClosedIso (F.obj x) (A.obj c)) {n : T → ℕ}
    (hn : ∀ s t, n (op s t) = n s + n t) (hx : Function.Bijective fun t => power x (n t) u)
    (hy : ∀ t, ClosedIso (power (B.obj c) (n t) (B.obj o)) (y.obj t)) [∀ X Y, IsIso (G.μ X Y)]
    (hG : IsQuotient G) (hG' : Function.Bijective G.obj) :
    QuasiIsomorphicOver (K := K) ⟨⟨E⟩, fun t => power x (n t) u⟩ ⟨⟨D⟩, fun t => G.obj ⟨t⟩⟩ := by
  obtain ⟨P, p, q, hp, hq, -⟩ := h.exists_roof
  have hp' := hp.1
  have hq' := hq.1
  obtain ⟨e, he, -⟩ := hp.2.2
  obtain ⟨e', he', -⟩ := hq.2.2
  obtain ⟨eu, heu, hu'⟩ := PathSpan.exists_isSelfUnit (F := F) (G := p) hu P.isSelfUnit
    (hFu.trans (.symm ⟨e o, he o⟩)) (A.isSelfUnit.of_closedIso (.symm ⟨e o, he o⟩))
  obtain ⟨ex, hex⟩ := hFx.trans (.symm ⟨e c, he c⟩)
  let v : PathSpan F p := PathSpan.ofIso eu heu
  let z : PathSpan F p := PathSpan.ofIso ex hex
  let w : ObjectFamily K (PathSpan F p) op := .powers z n (fun _ => v) hn fun _ _ => by
    obtain ⟨e, he, -⟩ := hu'
    exact ⟨e, he⟩
  let H := (PathSpan.snd F p).comp q
  have hμ (X Y : PathSpan F p) : IsIso (H.μ X Y) :=
    inferInstanceAs (IsIso (q.μ _ _ ≫ q.map ((PathSpan.snd F p).μ X Y)))
  have hw (t : T) : ClosedIso (H.obj (w.obj t)) (y.obj t) := by
    refine (H.closedIso_power z v (n t)).symm.trans (.trans ?_ (hy t))
    generalize n t = m
    induction m with
    | zero => exact ⟨e' o, he' o⟩
    | succ m ih => exact .tensor ⟨e' c, he' c⟩ ih
  choose a ha using hw
  let M := (ObjectFamily.map a ha).comp G
  have hμ' (s t : ObjectFamily.Index w) : IsIso (M.μ s t) :=
    inferInstanceAs (IsIso (G.μ _ _ ≫ G.map ((ObjectFamily.map a ha).μ s t)))
  have h₁ : QuasiIsomorphicOver (K := K) ⟨⟨ObjectFamily.Index w⟩, .mk⟩ ⟨⟨D⟩, fun t => G.obj ⟨t⟩⟩ :=
    .rel _ _ ⟨M, ⟨hG'.comp ⟨fun s t h => ObjectFamily.Index.ext (congrArg
      (fun c : ObjectFamily.Index y => c.val) h), fun t => ⟨⟨t.val⟩, rfl⟩⟩,
        hG.isQuasiFullyFaithful ((hF.snd hp).comp hq) ha,
          ⟨fun s t => inv (M.μ s t), fun s t => closedDegZero_inv _ (M.μ_mem s t),
            fun _ _ => IsIso.hom_inv_id _, fun _ _ => IsIso.inv_hom_id _⟩⟩, fun _ => rfl⟩
  let v' : ObjectFamily K E op := .powers x n (fun _ => u) hn fun _ _ => by
    obtain ⟨e, he, -⟩ := hu
    exact ⟨e, he⟩
  have hv (t : T) : ClosedIso ((PathSpan.fst F p).obj (w.obj t)) (v'.obj t) :=
    ((PathSpan.fst F p).closedIso_power z v (n t)).symm
  choose b hb using hv
  let N := (ObjectFamily.map b hb).comp (ObjectFamily.Index.eval v')
  have hN (s t : ObjectFamily.Index w) : IsIso (N.μ s t) :=
    have : IsIso ((ObjectFamily.Index.eval v').μ ((ObjectFamily.map b hb).obj s)
      ((ObjectFamily.map b hb).obj t)) := (v'.iso s.val t.val).isIso_hom
    inferInstanceAs (IsIso ((ObjectFamily.Index.eval v').μ _ _ ≫
      (ObjectFamily.Index.eval v').map ((ObjectFamily.map b hb).μ s t)))
  have h₂ : QuasiIsomorphicOver (K := K) ⟨⟨ObjectFamily.Index w⟩, .mk⟩
      ⟨⟨E⟩, fun t => power x (n t) u⟩ :=
    .rel _ _ ⟨N, ⟨hx.comp ⟨fun s t h => ObjectFamily.Index.ext h, fun t => ⟨⟨t⟩, rfl⟩⟩,
      fun s t => ObjectFamily.isHomologyIso_map b hb s t
        (PathSpan.isHomologyIso_leftHom (hp.2.1 _ _)),
      ⟨fun s t => inv (N.μ s t), fun s t => closedDegZero_inv _ (N.μ_mem s t),
        fun _ _ => IsIso.hom_inv_id _, fun _ _ => IsIso.inv_hom_id _⟩⟩, fun _ => rfl⟩
  exact .trans _ _ _ (.symm _ _ h₂) h₁

end Quotient

end MarkedCategory

end CategoryTheory
