import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne

/-!
# Chains of arrows between fixed vertices

In a quasicategory the simplices of maps out of `Δ[k]` with fixed values at the vertices restrict
to the product of the mapping spaces of consecutive vertices by a trivial fibration: the union of
the edges between consecutive vertices is inner anodyne in the simplex, one face at a time.

## Main definitions

* `SSet.chainsAt`, `SSet.chainsToArrows`

## Main results

* `SSet.exists_extension_chain`, `SSet.rlp_chainsToArrows`,
  `SSet.isWeakEquivalence_chainsToArrows`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra
open Canon.SimplicialSpace (frontIncl backIncl)
open Canon.SimplicialSpace (pairShape innerAnodyne_spine)

noncomputable section

namespace SSet

variable {X : SSet.{u}}

/-- The `r`-th edge between consecutive vertices of a simplex. -/
abbrev spineEdge {k : ℕ} (r : Fin k) : (Δ[1] : SSet.{u}) ⟶ Δ[k] :=
  stdSimplex.map (SimplexCategory.mkOfSucc r)

/-- The inclusion of the part over a vertex of a simplex. -/
abbrev atVertex {k : ℕ} {B : SSet.{u}} (r : Fin (k + 1)) : B ⟶ Δ[k] ⊗ B :=
  lift (const (stdSimplex.obj₀Equiv.symm r)) (𝟙 B)

theorem atVertex_app_eq {k : ℕ} {B : SSet.{u}} (r : Fin (k + 1)) {d : SimplexCategoryᵒᵖ}
    (t : (Δ[k] : SSet.{u}).obj d) (b : B.obj d)
    (h : ∀ i, (stdSimplex.objEquiv t).toOrderHom i = r) :
    (atVertex r).app d b = (t, b) :=
  Prod.ext (stdSimplex.ext _ _ fun i ↦ (h i).symm) rfl

/-- A family of arrows between consecutive vertices, with prescribed restriction to a part, is
the family of edges of a family of simplices. -/
theorem exists_extension_chain [Quasicategory X] {B : SSet.{u}} (A : B.Subcomplex) :
    ∀ (k : ℕ) (v : Fin (k + 1) → X _⦋0⦌) (G : Δ[k] ⊗ (A : SSet.{u}) ⟶ X)
      (_ : ∀ r, atVertex r ≫ G = const (v r)) (f : Fin k → (Δ[1] ⊗ B ⟶ X))
      (_ : ∀ r, atVertex 0 ≫ f r = const (v r.castSucc))
      (_ : ∀ r, atVertex 1 ≫ f r = const (v r.succ))
      (_ : ∀ r, spineEdge r ▷ (A : SSet.{u}) ≫ G = Δ[1] ◁ A.ι ≫ f r),
      ∃ H : Δ[k] ⊗ B ⟶ X, Δ[k] ◁ A.ι ≫ H = G ∧ (∀ r, spineEdge r ▷ B ≫ H = f r) ∧
        ∀ r, atVertex r ≫ H = const (v r) := by
  intro k
  induction k with
  | zero =>
    intro v G hG f _ _ _
    refine ⟨const (v 0), ?_, fun r ↦ r.elim0, fun r ↦ ?_⟩
    · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, a⟩ ↦ ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hG 0) d) a).symm.trans ?_
      exact congrArg (G.app d)
        (atVertex_app_eq (k := 0) 0 t a fun i ↦ Subsingleton.elim (α := Fin 1) _ _)
    · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact comp_const _ _
  | succ m ih =>
    intro v G hG f hf₀ hf₁ hfG
    have hmono : ∀ {a b : SimplexCategory} (θ : a ⟶ b), Function.Injective θ.toOrderHom →
        Mono (stdSimplex.{u}.map θ) := fun θ hθ ↦ by
      have : ∀ d, Mono ((stdSimplex.{u}.map θ).app d) := fun d ↦
        (mono_iff_injective _).2 fun z z' h ↦ stdSimplex.ext _ _ fun i ↦
          hθ (congrArg (fun w ↦ (stdSimplex.objEquiv w).toOrderHom i) h)
      exact NatTrans.mono_of_mono_app _
    let front := stdSimplex.{u}.map (frontIncl m 1)
    let back := stdSimplex.{u}.map (backIncl m 1)
    have hfront : ∀ (r : Fin m), spineEdge r ≫ front = spineEdge r.castSucc := fun r ↦ by
      refine (Functor.map_comp _ _ _).symm.trans (congrArg stdSimplex.map ?_)
      ext i : 3
      fin_cases i <;> rfl
    have hback : back = spineEdge (Fin.last m) := by
      refine congrArg stdSimplex.map ?_
      ext i : 3
      fin_cases i <;> rfl
    obtain ⟨H₀, hH₀G, hH₀f, hH₀v⟩ := ih (fun r ↦ v r.castSucc) (front ▷ _ ≫ G)
      (fun r ↦ by
        refine Eq.trans ?_ (hG r.castSucc)
        rw [← Category.assoc, lift_whiskerRight]
        refine congrArg (· ≫ G) (congrArg (lift · (𝟙 _)) ?_)
        rw [const_comp]
        rfl)
      (fun r ↦ f r.castSucc) (fun r ↦ hf₀ r.castSucc) (fun r ↦ (hf₁ r.castSucc).trans rfl)
      (fun r ↦ by rw [← comp_whiskerRight_assoc, hfront, hfG])
    have : Mono front := hmono _ fun i j h ↦ Fin.ext (congrArg Fin.val h :)
    have : Mono back := hmono _ fun i j h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h : m + (i : ℕ) = m + (j : ℕ)))
    let P : (Δ[m + 1] ⊗ B : SSet.{u}).Subcomplex :=
      (Subcomplex.range front).preimage (fst _ _)
    let Q : (Δ[m + 1] ⊗ B : SSet.{u}).Subcomplex :=
      (Subcomplex.range back).preimage (fst _ _)
    let p : (P : SSet.{u}) ⟶ X :=
      lift (Subcomplex.lift (P.ι ≫ fst _ _) (by
          rintro d _ ⟨z, rfl⟩
          exact z.2) ≫ inv (Subfunctor.toRange front))
        (P.ι ≫ snd _ _) ≫ H₀
    let q : (Q : SSet.{u}) ⟶ X :=
      lift (Subcomplex.lift (Q.ι ≫ fst _ _) (by
          rintro d _ ⟨z, rfl⟩
          exact z.2) ≫ inv (Subfunctor.toRange back))
        (Q.ι ≫ snd _ _) ≫ f (Fin.last m)
    have hp : ∀ d (t : (Δ[m] : SSet.{u}).obj d) (b : B.obj d)
        (h : (front.app d t, b) ∈ P.obj d), p.app d ⟨_, h⟩ = H₀.app d (t, b) := fun d t b h ↦ by
      refine congrArg (H₀.app d) (Prod.ext ?_ rfl)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.hom_inv_id (Subfunctor.toRange front)) d) t
    have hq : ∀ d (t : (Δ[1] : SSet.{u}).obj d) (b : B.obj d)
        (h : (back.app d t, b) ∈ Q.obj d),
        q.app d ⟨_, h⟩ = (f (Fin.last m)).app d (t, b) := fun d t b h ↦ by
      refine congrArg ((f (Fin.last m)).app d) (Prod.ext ?_ rfl)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (IsIso.hom_inv_id (Subfunctor.toRange back)) d) t
    have hPQ : ∀ d x (hP : x ∈ P.obj d) (hQ : x ∈ Q.obj d),
        p.app d ⟨x, hP⟩ = q.app d ⟨x, hQ⟩ := by
      rintro d ⟨x, b⟩ ⟨s, hs⟩ ⟨t, ht⟩
      obtain rfl : front.app d s = x := hs
      have key : ∀ i, (stdSimplex.objEquiv s).toOrderHom i = Fin.last m ∧
          (stdSimplex.objEquiv t).toOrderHom i = 0 := fun i ↦ by
        have e := congrArg Fin.val
          (congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom i) ht)
        change m + ((stdSimplex.objEquiv t).toOrderHom i).val =
          ((stdSimplex.objEquiv s).toOrderHom i).val at e
        have := ((stdSimplex.objEquiv s).toOrderHom i).isLt
        have h' : ((stdSimplex.objEquiv s).toOrderHom i).val < m + 1 := this
        exact ⟨Fin.ext (show _ = m by omega), Fin.ext (show _ = 0 by omega)⟩
      refine (hp d s b _).trans ?_
      refine Eq.trans ?_ ((hq d t b ⟨t, rfl⟩).symm.trans
        (congrArg (q.app d) (Subtype.ext (Prod.ext ht rfl))))
      rw [← atVertex_app_eq (Fin.last m) s b fun i ↦ (key i).1,
        ← atVertex_app_eq (k := 1) 0 t b fun i ↦ (key i).2]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hH₀v (Fin.last m)) d) b).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hf₀ (Fin.last m)) d) b).symm
    let S : (Δ[m + 1] : SSet.{u}).Subcomplex := pairShape (frontIncl m 1) (backIncl m 1)
    obtain ⟨F, hFP, hFQ⟩ := InfinityCat.exists_glue P Q (S.preimage (fst _ _))
      (fun d x hx ↦ hx) p q hPQ
    have w : S.ι ▷ (A : SSet.{u}) ≫ G = (S : SSet.{u}) ◁ A.ι ≫
        Subcomplex.lift (S.ι ▷ B) (by rintro d _ ⟨⟨z, b⟩, rfl⟩; exact z.2) ≫ F := by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ ?_
      rintro ⟨⟨x, hx⟩, a⟩
      show G.app d (x, a) = F.app d ⟨(x, a.1), hx⟩
      rcases hx with ⟨s, rfl⟩ | ⟨t, rfl⟩
      · refine Eq.trans ?_ ((hFP d _ _ (show (front.app d s, a.1) ∈ P.obj d from ⟨s, rfl⟩)).trans
          (hp d s a.1 _)).symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀G d) ((s, a) : (Δ[m] : SSet.{u}).obj d × (A : SSet.{u}).obj d)).symm
      · refine Eq.trans ?_ ((hFQ d _ _ (show (back.app d t, a.1) ∈ Q.obj d from ⟨t, rfl⟩)).trans
          (hq d t a.1 _)).symm
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hfG (Fin.last m)) d)
          ((t, a) : (Δ[1] : SSet.{u}).obj d × (A : SSet.{u}).obj d))
        exact congrArg (G.app d) (Prod.ext (ConcreteCategory.congr_hom
          (NatTrans.congr_app hback d) t) rfl)
    let sq := Subcomplex.unionProd.isPushout S A
    let K : (S.unionProd A : SSet.{u}) ⟶ X := sq.desc G
      (Subcomplex.lift (S.ι ▷ B) (by rintro d _ ⟨⟨z, b⟩, rfl⟩; exact z.2) ≫ F) w
    have hanod : innerAnodyneExtensions (S.unionProd A).ι :=
      innerAnodyneExtensions_pushoutObjObjι' (Subcomplex.unionProd.pushoutObjObj S A)
        (innerAnodyne_spine m 1)
    obtain ⟨H, hH⟩ := InfinityCat.exists_inner_extension hanod K
    have hHG : Δ[m + 1] ◁ A.ι ≫ H = G := by
      rw [← Subcomplex.unionProd.ι₁_ι_assoc, hH]
      exact IsPushout.inl_desc _ _ _ _
    have hHS : ∀ d (x : (Δ[m + 1] : SSet.{u}).obj d) (b : B.obj d) (hx : x ∈ S.obj d),
        H.app d (x, b) = F.app d ⟨(x, b), hx⟩ := fun d x b hx ↦ by
      have e : S.ι ▷ B ≫ H =
          Subcomplex.lift (S.ι ▷ B) (by rintro d _ ⟨⟨z, b⟩, rfl⟩; exact z.2) ≫ F := by
        rw [← Subcomplex.unionProd.ι₂_ι_assoc, hH]
        exact IsPushout.inr_desc _ _ _ _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e d)
        ((⟨x, hx⟩, b) : (S : SSet.{u}).obj d × B.obj d)
    refine ⟨H, hHG, fun r ↦ ?_, fun r ↦ ?_⟩
    · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, b⟩ ↦ ?_
      show H.app d ((spineEdge r).app d t, b) = (f r).app d (t, b)
      induction r using Fin.lastCases with
      | last =>
        rw [← hback]
        exact (hHS d _ b (Or.inr ⟨t, rfl⟩)).trans
          ((hFQ d _ _ (show (back.app d t, b) ∈ Q.obj d from ⟨t, rfl⟩)).trans (hq d t b _))
      | cast r =>
        rw [← hfront]
        refine ((hHS d (front.app d ((spineEdge r).app d t)) b (Or.inl ⟨_, rfl⟩)).trans
          ((hFP d _ _ (show (front.app d ((spineEdge r).app d t), b) ∈ P.obj d from ⟨_, rfl⟩)).trans
            (hp d _ b _))).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hH₀f r) d)
          ((t, b) : (Δ[1] : SSet.{u}).obj d × B.obj d)
    · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
      induction r using Fin.lastCases with
      | last =>
        have e : (atVertex (Fin.last (m + 1))).app d b =
            (back.app d ((const (stdSimplex.obj₀Equiv.symm 1) : B ⟶ Δ[1]).app d b), b) :=
          Prod.ext (stdSimplex.ext _ _ fun i ↦ rfl) rfl
        show H.app d ((atVertex (Fin.last (m + 1))).app d b) = _
        rw [e]
        refine ((hHS d _ b (Or.inr ⟨_, rfl⟩)).trans
          ((hFQ d _ _ (show (back.app d _, b) ∈ Q.obj d from ⟨_, rfl⟩)).trans
            (hq d _ b _))).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf₁ (Fin.last m)) d) b
      | cast r =>
        have e : (atVertex r.castSucc).app d b =
            (front.app d ((const (stdSimplex.obj₀Equiv.symm r) : B ⟶ Δ[m]).app d b), b) :=
          Prod.ext (stdSimplex.ext _ _ fun i ↦ rfl) rfl
        show H.app d ((atVertex r.castSucc).app d b) = _
        rw [e]
        refine ((hHS d _ b (Or.inl ⟨_, rfl⟩)).trans
          ((hFP d _ _ (show (front.app d _, b) ∈ P.obj d from ⟨_, rfl⟩)).trans
            (hp d _ b _))).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hH₀v r) d) b

variable {k : ℕ}

/-- The maps out of a simplex with given values at the vertices. -/
def chainsAt (X : SSet.{u}) (v : Fin (k + 1) → X _⦋0⦌) : ((ihom Δ[k]).obj X).Subcomplex where
  obj d := {σ | ∀ r, (Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) X).app d σ =
    X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (v r)}
  map {d d'} g σ hσ r := by
    rw [NatTrans.naturality_apply, hσ r, ← Functor.map_comp_apply]
    rfl

theorem chainsAt_ι_evalVertex (v : Fin (k + 1) → X _⦋0⦌) (r : Fin (k + 1)) :
    (chainsAt X v).ι ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) X = const (v r) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ σ.2 r

theorem atVertex_uncurry {B : SSet.{u}} (u : B ⟶ (ihom Δ[k]).obj X) (r : Fin (k + 1)) :
    atVertex r ≫ uncurry u = u ≫ Canon.evalVertex (stdSimplex.obj₀Equiv.symm r) X :=
  (Canon.comp_evalVertex u _).symm

theorem exists_homSpace_lift {B : SSet.{u}} {a b : X _⦋0⦌} (c : Δ[1] ⊗ B ⟶ X)
    (h₀ : atVertex 0 ≫ c = const a) (h₁ : atVertex 1 ≫ c = const b) :
    ∃ l : B ⟶ homSpace X a b, homSpaceCylinder l = c := by
  refine ⟨pullback.lift (curry c) (stdSimplex.isTerminalObj₀.from _) ?_, ?_⟩
  · rw [comp_lift, comp_lift, comp_const, comp_const, ← lift_const_uncurry,
      ← lift_const_uncurry, uncurry_curry, h₀, h₁]
  · exact (congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _)

theorem exists_chainsToArrow (v : Fin (k + 1) → X _⦋0⦌) (r : Fin k) :
    ∃ l : (chainsAt X v : SSet.{u}) ⟶ homSpace X (v r.castSucc) (v r.succ),
      homSpaceCylinder l = spineEdge r ▷ _ ≫ uncurry (chainsAt X v).ι := by
  refine exists_homSpace_lift _ ?_ ?_ <;>
  · rw [← chainsAt_ι_evalVertex v, ← atVertex_uncurry, ← Category.assoc, lift_whiskerRight]
    refine congrArg (fun z ↦ lift z (𝟙 _) ≫ uncurry (chainsAt X v).ι) ?_
    rw [const_comp]
    rfl

/-- The arrow between two consecutive vertices of a chain. -/
def chainArrow (v : Fin (k + 1) → X _⦋0⦌) (r : Fin k) :
    (chainsAt X v : SSet.{u}) ⟶ homSpace X (v r.castSucc) (v r.succ) :=
  (exists_chainsToArrow v r).choose

theorem chainArrow_spec (v : Fin (k + 1) → X _⦋0⦌) (r : Fin k) :
    homSpaceCylinder (chainArrow v r) = spineEdge r ▷ _ ≫ uncurry (chainsAt X v).ι :=
  (exists_chainsToArrow v r).choose_spec

/-- The arrows between consecutive vertices of a chain. -/
def chainsToArrows (v : Fin (k + 1) → X _⦋0⦌) :
    (chainsAt X v : SSet.{u}) ⟶ ∏ᶜ fun r : Fin k ↦ homSpace X (v r.castSucc) (v r.succ) :=
  Pi.lift (chainArrow v)

/-- The arrows of chains have all lifts against monomorphisms. -/
theorem rlp_chainsToArrows [Quasicategory X] (v : Fin (k + 1) → X _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (chainsToArrows v) := by
  intro A₀ B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let A := Subcomplex.range i
  let e : A₀ ⟶ (A : SSet.{u}) := Subfunctor.toRange i
  have he : e ≫ A.ι = i := Subfunctor.toRange_ι _
  let a' : (A : SSet.{u}) ⟶ (chainsAt X v : SSet.{u}) := inv e ≫ a
  let g : (A : SSet.{u}) ⟶ (ihom Δ[k]).obj X := a' ≫ (chainsAt X v).ι
  let fr : Fin k → (Δ[1] ⊗ B ⟶ X) := fun r ↦ homSpaceCylinder (b ≫ Pi.π _ r)
  have hw : ∀ r, a' ≫ chainArrow v r = A.ι ≫ b ≫ Pi.π _ r := fun r ↦ by
    rw [← cancel_epi e]
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
    rw [he, ← sq.w_assoc, chainsToArrows, Pi.lift_π]
    simp only [a', IsIso.hom_inv_id_assoc]
  obtain ⟨H, hHA, hHf, hHv⟩ := exists_extension_chain A k v (uncurry g)
    (fun r ↦ by rw [atVertex_uncurry, Category.assoc, chainsAt_ι_evalVertex, comp_const]) fr
    (fun r ↦ lift_const_zero_homSpaceCylinder _) (fun r ↦ lift_const_one_homSpaceCylinder _)
    (fun r ↦ by
      rw [uncurry_natural_left, ← whisker_exchange_assoc, ← chainArrow_spec,
        ← homSpaceCylinder_comp, hw, homSpaceCylinder_comp])
  have hmem : Subcomplex.range (curry H) ≤ chainsAt X v := by
    rintro d _ ⟨z, rfl⟩ r
    have := ConcreteCategory.congr_hom (NatTrans.congr_app ((Canon.comp_evalVertex (curry H)
      (stdSimplex.obj₀Equiv.symm r)).trans ((congrArg _ (uncurry_curry H)).trans (hHv r))) d) z
    exact this
  let l : B ⟶ (chainsAt X v : SSet.{u}) := Subcomplex.lift (curry H) hmem
  refine CommSq.HasLift.mk' ⟨l, ?_, Pi.hom_ext _ _ fun r ↦ homSpaceCylinder_injective ?_⟩
  · rw [← cancel_mono (chainsAt X v).ι, ← he, Category.assoc, Category.assoc, Subcomplex.lift_ι,
      ← curry_natural_left, hHA, curry_uncurry]
    simp only [g, a', Category.assoc, IsIso.hom_inv_id_assoc]
  · rw [Category.assoc, chainsToArrows, Pi.lift_π, homSpaceCylinder_comp, chainArrow_spec,
      whisker_exchange_assoc, ← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
    exact hHf r

/-- The arrows of chains are a weak equivalence. -/
theorem isWeakEquivalence_chainsToArrows [Quasicategory X] (v : Fin (k + 1) → X _⦋0⦌) :
    Canon.IsWeakEquivalence (chainsToArrows v) :=
  Canon.IsWeakEquivalence.of_rlp (rlp_chainsToArrows v)

end SSet

end
