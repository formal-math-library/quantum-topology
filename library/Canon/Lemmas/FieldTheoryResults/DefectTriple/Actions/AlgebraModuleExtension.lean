/-
Extension of sections from algebra colours and a value at the module colour.
-/
import Canon.Lemmas.InfinityCat.RelativeCylinderLift
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.AlgebraPairs

/-!
# Extension from algebra colours and a module

An object at the module colour has a unique edge to any given object over the empty set.  So
families of maps on the families of algebra colours, and of objects at the module colour, extend
to families of sections on the morphisms that absorb no algebra colour that keep coCartesian ones
(Lurie, *Higher algebra*, 4.2.1.20 and Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.NonAbsorbing.exists_pairCylinder`: the edges to the empty family.
* `NonAbsorbing.exists_extension_algebra_module`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.KanExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple.NonAbsorbing

/-- The vertex of the module colour. -/
abbrev moduleVertex : (nerve NonAbsorbing.{u}) _⦋0⦌ :=
  nerveEquiv.symm module

/-- The vertex of the empty family among those of algebra colours. -/
abbrev emptyVertex : (nerve Algebras.{u}) _⦋0⦌ :=
  nerveEquiv.symm (⟨empty, isAlgebra_empty⟩ : Algebras.{u})

/-- The arrow to the empty family starts at the module colour. -/
theorem pairMap_zero : pairMap.{u}.app _ (stdSimplex.obj₀Equiv.symm 0) = moduleVertex :=
  ComposableArrows.ext₀ rfl

/-- The arrow to the empty family ends at the empty family. -/
theorem pairMap_one : pairMap.{u}.app _ (stdSimplex.obj₀Equiv.symm 1) =
    (nerveMap algebraInclusion).app _ emptyVertex :=
  ComposableArrows.ext₀ rfl

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) {K : SSet.{u}}
  (S : K.Subcomplex) (gA : nerve Algebras.{u} ⊗ K ⟶ V)
  (hgA : gA ≫ q = fst _ _ ≫ nerveMap (algebraInclusion ⋙ index))
  (m : K ⟶ V) (hm : m ≫ q = SSet.const ((nerveMap index).app _ moduleVertex))
  (G₀ : nerve NonAbsorbing.{u} ⊗ (S : SSet.{u}) ⟶ V)
  (hG₀ : G₀ ≫ q = fst _ _ ≫ nerveMap index)
  (hA₀ : nerveMap algebraInclusion ▷ (S : SSet.{u}) ≫ G₀ = nerve Algebras.{u} ◁ S.ι ≫ gA)
  (hm₀ : lift (SSet.const moduleVertex) (𝟙 _) ≫ G₀ = S.ι ≫ m)

include hq hgA hm hG₀ hA₀ hm₀

/-- The edges from the values at the module colour to those at the empty family. -/
theorem exists_pairCylinder :
    ∃ F : K ⊗ Δ[1] ⟶ V, F ≫ q = snd _ _ ≫ pairMap ≫ nerveMap index ∧
      ι₀ ≫ F = m ∧ ι₁ ≫ F = lift (SSet.const emptyVertex) (𝟙 K) ≫ gA ∧
      S.ι ▷ Δ[1] ≫ F = lift (snd _ _ ≫ pairMap) (fst _ _) ≫ G₀ := by
  obtain ⟨F, hS, h₀, h₁, hF⟩ := IsFinalOver.exists_cylinder_lift (π := q) S
    (lift (snd _ _ ≫ pairMap) (fst _ _) ≫ G₀) (g₀ := m)
    (g₁ := lift (SSet.const emptyVertex) (𝟙 K) ≫ gA) (by
      rw [comp_lift_assoc, ← Category.assoc, ι₀_snd, ι₀_fst, const_comp, pairMap_zero]
      exact hm₀) (by
      rw [comp_lift_assoc, ← Category.assoc, ι₁_snd, ι₁_fst, const_comp, pairMap_one,
        ← const_comp, comp_lift_assoc, comp_const, Category.comp_id]
      have e := congrArg (lift (SSet.const emptyVertex) (𝟙 (S : SSet.{u})) ≫ ·) hA₀
      simp only [lift_whiskerRight_assoc, lift_whiskerLeft_assoc, Category.id_comp] at e
      exact e)
    (snd _ _ ≫ pairMap ≫ nerveMap index) (by
      ext d ⟨c, t⟩
      exact congrArg (fun φ : nerve NonAbsorbing.{u} ⊗ (S : SSet.{u}) ⟶ NFin.{u} =>
        φ.app d (pairMap.app d t, c)) hG₀)
    (hm.trans (by
      change _ = (ι₀ ≫ snd _ _) ≫ pairMap ≫ nerveMap index
      rw [ι₀_snd]
      exact ((const_comp _ _).trans
        (congrArg SSet.const (congrArg ((nerveMap index).app _) pairMap_zero))).symm)) (by
      change lift (SSet.const emptyVertex) (𝟙 K) ≫ gA ≫ q =
        (ι₁ ≫ snd _ _) ≫ pairMap ≫ nerveMap index
      rw [ι₁_snd, hgA]
      refine (lift_fst_assoc _ _ _).trans ((const_comp _ _).trans ?_)
      exact ((const_comp _ _).trans
        (congrArg SSet.const (congrArg ((nerveMap index).app _) pairMap_one))).symm) fun k c _ => by
      refine hq.isFinalOver_of_app_eq_zero ?_
      refine (congrArg (fun φ : nerve Algebras.{u} ⊗ K ⟶ NFin.{u} => φ.app (op ⦋0⦌)
        (emptyVertex, K.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)).op c)) hgA).trans ?_
      exact ComposableArrows.ext₀ rfl
  exact ⟨F, hF, h₀, h₁, hS⟩

omit hq hgA hm hG₀ hA₀ hm₀ in
/-- The inclusion of the families of algebra colours is a monomorphism. -/
theorem mono_nerveMap_algebraInclusion : Mono (nerveMap algebraInclusion.{u}) := by
  have : ∀ d, Mono ((nerveMap algebraInclusion.{u}).app d) := fun d => (mono_iff_injective _).2
    (nerveMap_app_injective _ (fun _ _ h => ObjectProperty.FullSubcategory.ext h) d)
  exact NatTrans.mono_of_mono_app _

/-- The data on the chains of algebra colours and the arrow to the empty family. -/
theorem exists_algebraOrPair_map :
    ∃ g : (algebraOrPair.{u} : SSet.{u}) ⊗ K ⟶ V,
      g ≫ q = fst _ _ ≫ algebraOrPair.ι ≫ nerveMap index ∧
      algebraOrPair.ι ▷ (S : SSet.{u}) ≫ G₀ = (algebraOrPair : SSet.{u}) ◁ S.ι ≫ g ∧
      (∀ d (x : (nerve Algebras.{u}).obj d) (t : K.obj d),
        g.app d (⟨(nerveMap algebraInclusion).app d x, Or.inl ⟨x, rfl⟩⟩, t) = gA.app d (x, t)) ∧
      ∀ d (t : K.obj d), g.app d (⟨(SSet.const moduleVertex : K ⟶ _).app d t,
        Or.inr ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app d t,
          congrArg (fun φ : K ⟶ nerve NonAbsorbing.{u} => φ.app d t)
            ((const_comp _ _).trans (congrArg SSet.const pairMap_zero))⟩⟩, t) = m.app d t := by
  classical
  obtain ⟨F, hF, hF₀, hF₁, hFS⟩ := exists_pairCylinder hq S gA hgA m hm G₀ hG₀ hA₀ hm₀
  have := mono_nerveMap_algebraInclusion.{u}
  let cA : nerve Algebras.{u} ⟶ (ihom K).obj V :=
    MonoidalClosed.curry ((β_ K (nerve Algebras.{u})).hom ≫ gA)
  let cP : Δ[1] ⟶ (ihom K).obj V := MonoidalClosed.curry F
  have hvert : cA.app _ emptyVertex = cP.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    apply (homVertexEquiv K V).symm.injective
    rw [homVertexEquiv_symm_app, homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry]
    refine Eq.trans ?_ hF₁.symm
    ext d t
    rfl
  have : IsIso (Subcomplex.toRange (nerveMap algebraInclusion.{u})) := inferInstance
  have : IsIso (Subcomplex.toRange pairMap.{u}) := inferInstance
  have hinv : ∀ {A : SSet.{u}} (j : A ⟶ nerve NonAbsorbing.{u}) [IsIso (Subcomplex.toRange j)]
      (c : A ⟶ (ihom K).obj V) (d) (x : (nerve NonAbsorbing.{u}).obj d) (y : A.obj d)
      (h : x ∈ (Subcomplex.range j).obj d), j.app d y = x →
        (inv (Subcomplex.toRange j) ≫ c).app d ⟨x, h⟩ = c.app d y :=
    fun {A} j _ c d x y _ e => by
      subst e
      exact congrArg (c.app d)
        (congrArg (fun φ : A ⟶ A => φ.app d y) (IsIso.hom_inv_id (Subcomplex.toRange j)))
  obtain ⟨R, hRA, hRP⟩ := exists_glue (Subcomplex.range (nerveMap algebraInclusion.{u}))
    (Subcomplex.range pairMap.{u}) algebraOrPair le_rfl
    (inv (Subcomplex.toRange _) ≫ cA) (inv (Subcomplex.toRange _) ≫ cP) (by
      rintro d x ⟨y, rfl⟩ ⟨a, ha⟩
      have hb : ∀ i, stdSimplex.asOrderHom a i = 1 := fun i => by
        have h := (mem_range_algebraInclusion_iff _).1 ⟨y, rfl⟩ i
        rw [← ha, pairMap_obj] at h
        rcases Fin.exists_fin_two.1 ⟨stdSimplex.asOrderHom a i, rfl⟩ with e | e
        · rw [e] at h
          exact absurd h not_isAlgebra_module
        · exact e
      obtain rfl : a = (Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 1) := by
        obtain ⟨⟨k⟩⟩ := d
        exact SSet.stdSimplex.ext _ _ hb
      obtain rfl : y = (nerve Algebras.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          emptyVertex := by
        refine (mono_iff_injective ((nerveMap algebraInclusion.{u}).app d)).1 inferInstance ?_
        refine ha.symm.trans ((NatTrans.naturality_apply pairMap _ _).trans ?_)
        rw [pairMap_one]
        exact (NatTrans.naturality_apply (nerveMap algebraInclusion) _ _).symm
      refine (hinv (nerveMap algebraInclusion) cA d _ _ _ rfl).trans ?_
      refine Eq.trans ?_ (hinv pairMap cP d _ _ _ ha).symm
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hvert])
  have hUA : K ◁ Subcomplex.lift (nerveMap algebraInclusion)
      (le_sup_left : _ ≤ algebraOrPair.{u}) ≫ MonoidalClosed.uncurry R =
        (β_ K (nerve Algebras.{u})).hom ≫ gA := by
    rw [← MonoidalClosed.uncurry_natural_left]
    refine (congrArg MonoidalClosed.uncurry ?_).trans (MonoidalClosed.uncurry_curry _)
    ext d y
    exact (hRA d _ (Or.inl ⟨y, rfl⟩) ⟨y, rfl⟩).trans
      (hinv (nerveMap algebraInclusion) cA d _ y _ rfl)
  have hUP : K ◁ Subcomplex.lift pairMap (le_sup_right : _ ≤ algebraOrPair.{u}) ≫
      MonoidalClosed.uncurry R = F := by
    rw [← MonoidalClosed.uncurry_natural_left]
    refine (congrArg MonoidalClosed.uncurry ?_).trans (MonoidalClosed.uncurry_curry _)
    ext d y
    exact (hRP d _ (Or.inr ⟨y, rfl⟩) ⟨y, rfl⟩).trans (hinv pairMap cP d _ y _ rfl)
  refine ⟨(β_ _ _).hom ≫ MonoidalClosed.uncurry R, ?_, ?_,
    fun d y t => congrArg (fun φ : K ⊗ nerve Algebras.{u} ⟶ V => φ.app d (t, y)) hUA,
    fun d t => ?_⟩
  · ext d ⟨⟨x, hx⟩, t⟩
    rcases id hx with ⟨y, rfl⟩ | ⟨a, rfl⟩
    · exact (congrArg (q.app d)
        (congrArg (fun φ : K ⊗ nerve Algebras.{u} ⟶ V => φ.app d (t, y)) hUA)).trans
          (congrArg (fun φ : nerve Algebras.{u} ⊗ K ⟶ NFin.{u} => φ.app d (y, t)) hgA)
    · exact (congrArg (q.app d)
        (congrArg (fun φ : K ⊗ Δ[1] ⟶ V => φ.app d (t, a)) hUP)).trans
          (congrArg (fun φ : K ⊗ Δ[1] ⟶ NFin.{u} => φ.app d (t, a)) hF)
  · ext d ⟨⟨x, hx⟩, t⟩
    rcases id hx with ⟨y, rfl⟩ | ⟨a, rfl⟩
    · exact (congrArg (fun φ : nerve Algebras.{u} ⊗ (S : SSet.{u}) ⟶ V => φ.app d (y, t))
        hA₀).trans
          (congrArg (fun φ : K ⊗ nerve Algebras.{u} ⟶ V => φ.app d (t.1, y)) hUA).symm
    · exact (congrArg (fun φ : (S : SSet.{u}) ⊗ Δ[1] ⟶ V => φ.app d (t, a)) hFS).symm.trans
        (congrArg (fun φ : K ⊗ Δ[1] ⟶ V => φ.app d (t.1, a)) hUP).symm
  · refine Eq.trans ?_ (congrArg (fun φ : K ⟶ V => φ.app d t) hF₀)
    refine Eq.trans ?_ (congrArg (fun φ : K ⊗ Δ[1] ⟶ V => φ.app d
      (t, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app d t)) hUP)
    refine congrArg (fun x => (MonoidalClosed.uncurry R).app d (t, x)) (Subtype.ext ?_)
    exact (congrArg (fun φ : K ⟶ nerve NonAbsorbing.{u} => φ.app d t)
      ((const_comp _ _).trans (congrArg SSet.const pairMap_zero))).symm

/-- **Families of maps on algebra colours that keep coCartesian morphisms, with values at the
module colour, extend to families of sections that keep coCartesian morphisms.** -/
theorem exists_extension_algebra_module
    (hgAk : ∀ t : K _⦋0⦌,
      KeepsCoCartesian q algebraInclusion (lift (𝟙 _) (SSet.const t) ≫ gA))
    (hG₀k : ∀ t : (S : SSet.{u}) _⦋0⦌,
      KeepsCoCartesian q (𝟭 _) (lift (𝟙 _) (SSet.const t) ≫ G₀)) :
    ∃ G : nerve NonAbsorbing.{u} ⊗ K ⟶ V, G ≫ q = fst _ _ ≫ nerveMap index ∧
      nerveMap algebraInclusion ▷ K ≫ G = gA ∧ lift (SSet.const moduleVertex) (𝟙 K) ≫ G = m ∧
      (∀ t : K _⦋0⦌, KeepsCoCartesian q (𝟭 _) (lift (𝟙 _) (SSet.const t) ≫ G)) ∧
      nerve NonAbsorbing.{u} ◁ S.ι ≫ G = G₀ := by
  obtain ⟨g, hgq, hg₀, hgA', hgm⟩ :=
    exists_algebraOrPair_map hq S gA hgA m hm G₀ hG₀ hA₀ hm₀
  let R' : (baseChains.{u} : SSet.{u}).Subcomplex := algebraOrPair.preimage baseChains.ι
  let ρ : (R' : SSet.{u}) ⟶ (algebraOrPair.{u} : SSet.{u}) :=
    { app := fun d => ↾fun y => ⟨y.1.1, y.2⟩ }
  have hR' : innerAnodyneExtensions R'.ι := by
    let e : (R' : SSet.{u}) ≅ (algebraOrPair.{u} : SSet.{u}) :=
      { hom := ρ
        inv := { app := fun d => ↾fun x => ⟨⟨x.1, algebraOrPair_le d x.2⟩, x.2⟩ } }
    refine (innerAnodyneExtensions.arrow_mk_iso_iff ?_).2 innerAnodyneExtensions_algebraOrPair
    exact Arrow.isoMk e (Iso.refl _) rfl
  have sq := Subcomplex.unionProd.isPushout R' S
  let f := sq.desc (baseChains.ι ▷ (S : SSet.{u}) ≫ G₀) (ρ ▷ K ≫ g) (by
    ext d ⟨x, t⟩
    exact congrArg (fun φ : (algebraOrPair.{u} : SSet.{u}) ⊗ (S : SSet.{u}) ⟶ V =>
      φ.app d (ρ.app d x, t)) hg₀)
  have hf : f ≫ q = (R'.unionProd S).ι ≫ fst _ _ ≫ baseChains.ι ≫ nerveMap index := by
    refine sq.hom_ext ?_ ?_
    · rw [sq.inl_desc_assoc, Category.assoc, hG₀]
      ext d ⟨x, t⟩
      rfl
    · rw [sq.inr_desc_assoc, Category.assoc, hgq]
      ext d ⟨x, t⟩
      rfl
  have hh : HasLiftingProperty (R'.unionProd S).ι q :=
    innerAnodyneExtensions_unionProd_ι' R' S hR' _ hq.isCoCartesianFibration.1.mem
  have sq' : CommSq f (R'.unionProd S).ι q (fst _ _ ≫ baseChains.ι ≫ nerveMap index) := ⟨hf⟩
  obtain ⟨gb, hgb, hgbq⟩ : ∃ gb : (baseChains.{u} : SSet.{u}) ⊗ K ⟶ V,
      (R'.unionProd S).ι ≫ gb = f ∧ gb ≫ q = fst _ _ ≫ baseChains.ι ≫ nerveMap index :=
    ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  have hbS : (baseChains.{u} : SSet.{u}) ◁ S.ι ≫ gb = baseChains.ι ▷ (S : SSet.{u}) ≫ G₀ := by
    rw [← Subcomplex.unionProd.ι₁_ι R' S, Category.assoc, hgb, sq.inl_desc]
  have hbR : R'.ι ▷ K ≫ gb = ρ ▷ K ≫ g := by
    rw [← Subcomplex.unionProd.ι₂_ι R' S, Category.assoc, hgb, sq.inr_desc]
  have hbA : algebraChains ▷ K ≫ gb = gA := by
    ext d ⟨y, t⟩
    exact (congrArg (fun φ : (R' : SSet.{u}) ⊗ K ⟶ V => φ.app d
      (⟨algebraChains.app d y, Or.inl ⟨y, rfl⟩⟩, t)) hbR).trans (hgA' d y t)
  obtain ⟨G, hGb, hGq, hGk, hG⟩ := exists_extension_base hq S.ι gb hgbq (fun t => by
    rw [show algebraChains ≫ lift (𝟙 (baseChains.{u} : SSet.{u})) (SSet.const t) ≫ gb =
      lift (𝟙 _) (SSet.const t) ≫ gA from by rw [← hbA]; rfl]
    exact hgAk t) G₀ hbS.symm hG₀ hG₀k
  refine ⟨G, hGq, ?_, ?_, hGk, hG⟩
  · rw [← hbA, ← hGb]
    rfl
  · ext d t
    let x : (algebraOrPair.{u} : SSet.{u}).obj d :=
      ⟨(SSet.const moduleVertex : K ⟶ nerve NonAbsorbing.{u}).app d t,
        Or.inr ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app d t,
          congrArg (fun φ : K ⟶ nerve NonAbsorbing.{u} => φ.app d t)
            ((const_comp _ _).trans (congrArg SSet.const pairMap_zero))⟩⟩
    refine (congrArg (fun φ : (baseChains.{u} : SSet.{u}) ⊗ K ⟶ V => φ.app d
      (⟨x.1, algebraOrPair_le d x.2⟩, t)) hGb).trans ?_
    exact (congrArg (fun φ : (R' : SSet.{u}) ⊗ K ⟶ V => φ.app d
      (⟨⟨x.1, algebraOrPair_le d x.2⟩, x.2⟩, t)) hbR).trans (hgm d t)

end FieldTheoryResults.DefectTriple.NonAbsorbing

end
