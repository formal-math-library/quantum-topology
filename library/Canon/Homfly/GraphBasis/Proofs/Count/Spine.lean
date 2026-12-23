/-
The colourings of a spine of a connected surface are no more than the weight of its marks.
-/
import Canon.Homfly.GraphBasis.Proofs.Count.FamilyWeight
import Canon.Homfly.GraphBasis.Proofs.Count.Marks
import Canon.Homfly.GraphBasis.Proofs.Spine.AbstractGraph
import Canon.Homfly.GraphBasis.Proofs.Spine.CycleRank
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Homfly.GraphBasis.Proofs.SpineVectors
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.GenusMonotone
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Small

/-!
# The count of the colourings of a spine

A spine of a connected surface of genus `g` is one strand, one annulus, or a connected graph of
coupons with at most `g` independent cycles.  The weight does not drop when the genus grows, so
the colourings with basis vectors at the coupons are no more than the weight of the marks in
genus `g`.

## Main results

* `SkeinStructure.GraphBasis.card_edgeColourings_le_genusWeight`: the count.
-/

open CategoryTheory MonoidalCategory DGGPR Module RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {ι : Type*} [Fintype ι] {V : ι → C}

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Fintype ι] in
/-- A member of a list of the simple objects has scalar endomorphisms only. -/
theorem finrank_end_eq_one (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (e : ι ≃ TensorCat.SimpleClass C) (he : ∀ i, Nonempty ((e i).out ≅ V i)) (i : ι) :
    finrank k (V i ⟶ V i) = 1 := by
  have : Simple (V i) := Simple.of_iso (X := V i) (Y := (e i).out) (he i).some.symm
  exact ((LinearEquiv.ofBijective (Algebra.linearMap k (End (V i)))
    (hS (V i) inferInstance)).finrank_eq.symm.trans (finrank_self k))

omit [Fintype ι] in
/-- A list of the simple objects of a modular category has the unit among its members. -/
theorem exists_index_unit (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (e : ι ≃ TensorCat.SimpleClass C)
    (he : ∀ i, Nonempty ((e i).out ≅ V i)) : ∃ i, Nonempty (V i ≅ 𝟙_ C) := by
  classical
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨ab, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have := Canon.simple_unit k (C := C)
  let f : ι ≃ Canon.SimpleClass C := e.trans TensorCat.otherSimpleClassEquiv.symm
  obtain ⟨u⟩ : Nonempty ((f (f.symm (Canon.SimpleClass.mk (𝟙_ C)))).rep ≅
      V (f.symm (Canon.SimpleClass.mk (𝟙_ C)))) := he _
  rw [f.apply_symm_apply] at u
  exact ⟨_, ⟨u.symm ≪≫ (Canon.SimpleClass.rep_mk _).some⟩⟩

/-- **The count of a spine.**  Over a list of the simple objects of a modular category the
colourings of a spine of a connected surface of genus `g`, with basis vectors at the coupons, are
no more than the weight of the marks in genus `g`. -/
theorem card_edgeColourings_le_genusWeight (hmod : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (e : ι ≃ TensorCat.SimpleClass C)
    (he : ∀ i, Nonempty ((e i).out ≅ V i)) {dual : ι → ι}
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) {S : DecoratedSurface C}
    [ConnectedSpace S.surface.carrier] (ν : MarkedPoint C S.surface → ι)
    (hν : ∀ p ∈ S.marks, V (ν p) = p.colour)
    (M : DecoratedCobordism DecoratedSurface.empty S) (hM : M.graph.IsSpine) (g : ℕ)
    (hg : Nonempty (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Model.surface g).carrier)) :
    Nat.card (Σ c : M.edgeColourings V, ∀ v, Fin (finrank k (vertexSpace V M c v))) ≤
      genusWeight dual (fusionWeight k V) g (∑ p ∈ S.finite_marks.toFinset,
        {if p.positive then ν p else dual (ν p)}) := by
  classical
  rcases isEmpty_or_nonempty (M.edgeColourings V) with hempty | ⟨⟨c₀, hc₀⟩⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  obtain ⟨hV, -, -, hH⟩ := exists_dual_finrank_hom hmod hS e he
  obtain ⟨i₀, ⟨u₀⟩⟩ := exists_index_unit hmod hS e he
  have := hmod.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hmod.1.1.monoidalLinear
  have hend := finrank_end_eq_one hS e he
  have hmono : ∀ {a b : ℕ}, a ≤ b → ∀ A, genusWeight dual (fusionWeight k V) a A ≤
      genusWeight dual (fusionWeight k V) b A := fun h A =>
    genusWeight_fusionWeight_mono hdual u₀ h A
  have hrow := sum_freeLabel_eq M hV dual c₀ (eq_of_mem_edgeColourings hc₀) ν hν
  let Γ := M.graph.diagram.graph
  have hbot : ∀ v, Γ.legs v false = [] := fun v => IsSpine.legs_bottom hM v
  have hcard : Fintype.card (InnerRibbon Γ) ≤ g + (Γ.coupons - 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact IsSpine.card_innerRibbon_le hM hg.some.toHomeomorph
  have hsum : Nat.card (Σ c : M.edgeColourings V, ∀ v, Fin (finrank k (vertexSpace V M c v))) =
      ∑ c : {c : Fin Γ.ribbons → ι //
        ∀ b, Γ.IsFree b → V (c b.1) = M.graph.diagram.colouring.ribbon b.1},
      ∏ v, finrank k
        (Γ.baseColour (fun r => V (c.1 r)) v false ⟶ Γ.baseColour (fun r => V (c.1 r)) v true) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_pi, Fintype.card_fin]
    refine Fintype.sum_equiv ?_ _ _ ?_
    · exact Equiv.subtypeEquivRight fun c => ⟨eq_of_mem_edgeColourings, mem_edgeColourings⟩
    · exact fun c => rfl
  rw [hsum, ← hrow]
  rcases Nat.eq_zero_or_pos Γ.coupons with h0 | hpos
  · -- one annulus or one strand
    have hempty : IsEmpty (Fin Γ.coupons) := h0 ▸ Fin.isEmpty
    simp only [Fintype.prod_empty, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
    have hone : Γ.ribbons = 1 := IsSpine.ribbons_eq_one hM h0
    have hsub : Subsingleton (Fin Γ.ribbons) := by
      rw [hone]
      infer_instance
    let r₀ : Fin Γ.ribbons := ⟨0, by omega⟩
    have hfree : ∀ x, Γ.IsFree (r₀, x) ↔ Γ.annular r₀ = false := fun x =>
      ⟨fun h => h.1, fun h => ⟨h, fun c => Fin.elim0 (h0 ▸ c)⟩⟩
    cases ha : Γ.annular r₀
    · have hfilter : Finset.univ.filter Γ.IsFree = Finset.univ := Finset.filter_true_of_mem
        fun b _ => by
          rw [show b = (r₀, b.2) from Prod.ext (Subsingleton.elim _ _) rfl]
          exact (hfree b.2).2 ha
      have hle : Fintype.card {c : Fin Γ.ribbons → ι //
          ∀ b, Γ.IsFree b → V (c b.1) = M.graph.diagram.colouring.ribbon b.1} ≤ 1 :=
        Fintype.card_le_one_iff.2 fun c c' => Subtype.ext (funext fun r => hV (by
          obtain rfl := Subsingleton.elim r₀ r
          rw [c.2 _ ((hfree true).2 ha), c'.2 _ ((hfree true).2 ha)]))
      refine hle.trans (le_trans ?_ (hmono g.zero_le _))
      rw [hfilter, Fintype.sum_prod_type, Fintype.sum_subsingleton _ r₀, Fintype.sum_bool,
        genusWeight, Multiset.singleton_add]
      simp only [freeLabel]
      cases Γ.dir r₀ <;>
        simp [fusionWeight_pair hend hdual, Multiset.cons_swap (dual (c₀ r₀)), ← Multiset.cons_zero]
    · have hfilter : Finset.univ.filter Γ.IsFree = ∅ := Finset.filter_false_of_mem
        fun b _ h => by simpa [Subsingleton.elim b.1 r₀, ha] using h.1
      rw [hfilter, Finset.sum_empty]
      have h1 : 1 ≤ g := by
        have : 0 < Fintype.card (InnerRibbon Γ) :=
          Fintype.card_pos_iff.2 ⟨⟨r₀, fun x h => by simpa [ha] using h.1⟩⟩
        omega
      refine le_trans ?_ (hmono h1 0)
      rw [genusWeight_one_zero hend hdual]
      refine (Fintype.card_subtype_le _).trans_eq ?_
      rw [Fintype.card_fun, Fintype.card_fin, hone, pow_one]
  · obtain ⟨n, hn⟩ : ∃ n, Γ.coupons = n + 1 := ⟨Γ.coupons - 1, by omega⟩
    have hleg := IsSpine.exists_leg hM hpos
    have hann : ∀ r, Γ.annular r = false := fun r => by
      obtain ⟨c, top, x, hx⟩ := hleg r
      by_contra h
      exact Γ.annular_not_leg r x c top (by simpa using h) hx
    have hmeet : ∀ b, Γ.IsFree b → ¬Γ.IsFree (b.1, !b.2) := fun b hb hb' => by
      obtain ⟨c, top, x, hx⟩ := hleg b.1
      by_cases hxb : x = b.2
      · subst hxb
        exact hb.2 c top hx
      · obtain rfl := Bool.eq_not.2 hxb
        exact hb'.2 c top hx
    have hconn : IsConnectedGraph (fun e : RibbonEdge Γ => couponAt e (!Γ.dir e.1))
        (fun e => couponAt e (Γ.dir e.1)) :=
      IsSpine.isConnectedGraph hM _ _ fun e => by
        cases Γ.dir e.1 <;> simp [Γ]
    have hedge := card_le_card_add_one_of_isConnectedGraph _ _ hconn
    have hinner : Fintype.card (InnerRibbon Γ) = Fintype.card (RibbonEdge Γ) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun r => by simp [hann r])
    rw [Fintype.card_fin] at hedge
    obtain ⟨g', hg'⟩ : ∃ g', Fintype.card (RibbonEdge Γ) = g' + n :=
      ⟨Fintype.card (RibbonEdge Γ) - n, by omega⟩
    rw [sum_prod_finrank_baseColour_eq_genusWeight Γ M.graph.diagram.colouring.ribbon hbot hV
      hdual hH c₀ (eq_of_mem_edgeColourings hc₀) hann hmeet hn hg' hconn]
    exact hmono (show g' ≤ g by omega) _

end SkeinStructure.GraphBasis

end
