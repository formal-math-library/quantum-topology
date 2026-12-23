import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.FunctorSpace
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The space of V-functors when V is replaced

Maps to the mapping space `Map(C, D)` of two V-∞-categories are the families of V-functors.  A
functor `t : V' ⟶ V` over `Δᵒᵖ` induces a map from the space of V'-functors to the space of
V-functors, and it is a trivial fibration when `t` is.

## Main definitions and results

* `ComplementaryLemmas.functorSpace.homEquiv`: maps to the mapping space are families of V-functors.
* `ComplementaryLemmas.functorSpace.push`: the map induced by `t`.
* `ComplementaryLemmas.functorSpace.trivialFibrations_push`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

section Ends

variable {A K L N N' : SSet.{u}} {t : N' ⟶ N}

/-- A homotopy lifts along a trivial fibration, with a prescribed lift of its ends and of its part
on a simplicial subset. -/
theorem exists_lift_ends (ht : SSet.trivialFibrations t) (i : A ⟶ K) [Mono i] (H : K ⊗ Δ[1] ⟶ N)
    (g : A ⊗ Δ[1] ⟶ N') (a₀ a₁ : K ⟶ N') (hg : g ≫ t = i ▷ Δ[1] ≫ H) (h₀ : a₀ ≫ t = ι₀ ≫ H)
    (h₁ : a₁ ≫ t = ι₁ ≫ H) (hg₀ : ι₀ ≫ g = i ≫ a₀) (hg₁ : ι₁ ≫ g = i ≫ a₁) :
    ∃ G : K ⊗ Δ[1] ⟶ N', G ≫ t = H ∧ i ▷ Δ[1] ≫ G = g ∧ ι₀ ≫ G = a₀ ∧ ι₁ ≫ G = a₁ := by
  let S := Subcomplex.range i
  let j : (S : SSet.{u}) ⟶ A := inv (Subcomplex.toRange i)
  have hj : j ≫ i = S.ι := by
    rw [IsIso.inv_comp_eq]
    exact (Subcomplex.toRange_ι i).symm
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_glueEnds S (j ▷ Δ[1] ≫ g) a₀ a₁
    (by rw [ι₀_comp_assoc, hg₀, ← hj, Category.assoc])
    (by rw [ι₁_comp_assoc, hg₁, ← hj, Category.assoc])
  let U := S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hends (d : SimplexCategoryᵒᵖ) (x : K.obj d) (j : Fin 2) : (x, endSimplex d j) ∈ U.obj d :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have sq : CommSq f U.ι t H := ⟨by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨k, s⟩, hk⟩ => ?_
    change t.app d (f.app d ⟨(k, s), hk⟩) = H.app d (k, s)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hk with hs | hk'
    · obtain ⟨e, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hs
      revert e
      refine Fin.forall_fin_two.2 ⟨fun hk _ => ?_, fun hk _ => ?_⟩
      · exact (congrArg (t.app d) (hf₀ d ⟨(k, _), hk⟩ rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) k)
      · exact (congrArg (t.app d) (hf₁ d ⟨(k, _), hk⟩ rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) k)
    · refine (congrArg (t.app d) (hf d ⟨(k, s), hk⟩ hk')).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg d)
        ((j.app d ⟨k, hk'⟩, s) : (A ⊗ Δ[1]).obj d)).trans ?_
      exact congrArg (fun z => H.app d (z, s))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hj d) ⟨k, hk'⟩)⟩
  have := ht U.ι (MorphismProperty.monomorphisms.infer_property _)
  refine ⟨sq.lift, sq.fac_right, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨a, s⟩ => ?_
    have ha : i.app d a ∈ S.obj d := ⟨a, rfl⟩
    refine (congrArg (fun φ => φ.app d ⟨(i.app d a, s),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ha)⟩) sq.fac_left).trans ((hf d _ ha).trans ?_)
    exact congrArg (fun z => g.app d (z, s)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.hom_inv_id (Subcomplex.toRange i)) d) a)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hends d x 0⟩) sq.fac_left).trans
      (hf₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hends d x 1⟩) sq.fac_left).trans
      (hf₁ d _ rfl)

end Ends

section Families

variable {N K L : SSet.{u}} {ρ : N ⟶ deltaOpNerve.{u}} {C D : CategoricalAlgebraOnSpace ρ}

/-- The map to the mapping space that a family of V-functors describes. -/
def FunctorFamily.toMap (F : FunctorFamily C D K) : K ⟶ functorSpace C D where
  app _ := ↾fun k => F.restrict (yonedaEquiv.symm k)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun k =>
    (congrArg (F.restrict ·) (uliftYonedaEquiv_symm_map θ k)).trans (F.restrict_restrict _ _).symm

variable (C D) in
/-- **Maps to the mapping space are the families of V-functors.** -/
@[simps]
def functorSpace.homEquiv : (K ⟶ functorSpace C D) ≃ FunctorFamily C D K where
  toFun f := (universalFamily C D).restrict f
  invFun F := F.toMap
  left_inv f := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun k => ?_
    refine ((universalFamily C D).restrict_restrict (yonedaEquiv.symm k) f).trans ?_
    rw [yonedaEquiv_symm_comp]
    exact restrict_universalFamily C D _
  right_inv F := by
    refine FunctorFamily.ext ?_ ?_
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      exact congrArg (fun z => F.map.app d (x.1, z)) (yonedaEquiv.apply_symm_apply x.2)
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      exact congrArg (fun z => F.trans.app d ((x.1.1, z), x.2))
        (yonedaEquiv.apply_symm_apply x.1.2)

/-- The family of V-functors of a restricted map to the mapping space. -/
theorem functorSpace.homEquiv_comp (g : L ⟶ K) (f : K ⟶ functorSpace C D) :
    functorSpace.homEquiv C D (g ≫ f) = (functorSpace.homEquiv C D f).restrict g :=
  ((universalFamily C D).restrict_restrict g f).symm

end Families

section Push

variable {N N' K L S T : SSet.{u}} {ρ : N ⟶ deltaOpNerve.{u}} {ρ' : N' ⟶ deltaOpNerve.{u}}
  [S.KanComplex] [T.KanComplex] {c : (enrichedCategoriesOn S ρ) _⦋0⦌}
  {d : (enrichedCategoriesOn T ρ) _⦋0⦌} {c' : (enrichedCategoriesOn S ρ') _⦋0⦌}
  {d' : (enrichedCategoriesOn T ρ') _⦋0⦌} (t : N' ⟶ N) (ht : t ≫ ρ = ρ')
  (hc : (⟨S, ‹_›, c'⟩ : CategoricalAlgebraOnSpace ρ').toHom ≫ t =
    (⟨S, ‹_›, c⟩ : CategoricalAlgebraOnSpace ρ).toHom)
  (hd : (⟨T, ‹_›, d'⟩ : CategoricalAlgebraOnSpace ρ').toHom ≫ t =
    (⟨T, ‹_›, d⟩ : CategoricalAlgebraOnSpace ρ).toHom)

/-- The family of V-functors of a family of V'-functors, for a functor `t : V' ⟶ V`. -/
@[simps]
def FunctorFamily.push (F : FunctorFamily (ρ := ρ') ⟨S, ‹_›, c'⟩ ⟨T, ‹_›, d'⟩ K) :
    FunctorFamily (ρ := ρ) ⟨S, ‹_›, c⟩ ⟨T, ‹_›, d⟩ K where
  map := F.map
  trans := F.trans ≫ t
  trans_zero := by rw [← Category.assoc, F.trans_zero, Category.assoc, hc]
  trans_one := by rw [← Category.assoc, F.trans_one, Category.assoc, hd]
  trans_over := by rw [Category.assoc, ht, F.trans_over]

/-- The map from the space of V'-functors to the space of V-functors, for `t : V' ⟶ V`. -/
def functorSpace.push : functorSpace (ρ := ρ') ⟨S, ‹_›, c'⟩ ⟨T, ‹_›, d'⟩ ⟶
    functorSpace (ρ := ρ) ⟨S, ‹_›, c⟩ ⟨T, ‹_›, d⟩ where
  app _ := ↾FunctorFamily.push t ht hc hd
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    FunctorFamily.ext rfl (Category.assoc _ _ _)

/-- The family of V-functors of a map to the mapping space, after `t`. -/
theorem functorSpace.homEquiv_comp_push
    (f : K ⟶ functorSpace (ρ := ρ') ⟨S, ‹_›, c'⟩ ⟨T, ‹_›, d'⟩) :
    functorSpace.homEquiv _ _ (f ≫ functorSpace.push t ht hc hd) =
      (functorSpace.homEquiv _ _ f).push t ht hc hd :=
  FunctorFamily.ext (SSet.hom_ext fun _ => rfl) (SSet.hom_ext fun _ => rfl)

/-- **The space of V-functors after a trivial fibration.** -/
theorem functorSpace.trivialFibrations_push (h : SSet.trivialFibrations t) :
    SSet.trivialFibrations (functorSpace.push t ht hc hd) := by
  intro L K i (hi : Mono i)
  refine ⟨fun {f g} sq => ?_⟩
  let F := functorSpace.homEquiv _ _ f
  let G := functorSpace.homEquiv _ _ g
  have hFG : F.push t ht hc hd = G.restrict i := by
    rw [← functorSpace.homEquiv_comp_push, sq.w]
    exact ((universalFamily _ _).restrict_restrict i g).symm
  have hm : F.map = S ◁ i ≫ G.map := congrArg FunctorFamily.map hFG
  have hT : F.trans ≫ t = (operatorsOn S ◁ i) ▷ Δ[1] ≫ G.trans := congrArg FunctorFamily.trans hFG
  have hi : Mono (operatorsOn S ◁ i) := SSet.mono_whiskerLeft _ i
  obtain ⟨H, hHt, hHi, hH₀, hH₁⟩ := exists_lift_ends h (operatorsOn S ◁ i) G.trans F.trans
    (fst _ _ ≫ (⟨S, ‹_›, c'⟩ : CategoricalAlgebraOnSpace ρ').toHom)
    (operatorsOnFamily G.map ≫ (⟨T, ‹_›, d'⟩ : CategoricalAlgebraOnSpace ρ').toHom)
    hT (by rw [Category.assoc, hc, G.trans_zero]) (by rw [Category.assoc, hd, G.trans_one])
    (by rw [F.trans_zero, whiskerLeft_fst_assoc])
    (by rw [F.trans_one, whiskerLeft_operatorsOnFamily_assoc, hm])
  let G' : FunctorFamily (ρ := ρ') ⟨S, ‹_›, c'⟩ ⟨T, ‹_›, d'⟩ K :=
    { map := G.map
      trans := H
      trans_zero := hH₀
      trans_one := hH₁
      trans_over := (congrArg (H ≫ ·) ht.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ρ) hHt).trans G.trans_over)) }
  refine ⟨⟨⟨(functorSpace.homEquiv _ _).symm G', (functorSpace.homEquiv _ _).injective ?_,
    (functorSpace.homEquiv _ _).injective ?_⟩⟩⟩
  · rw [functorSpace.homEquiv_comp, Equiv.apply_symm_apply]
    exact FunctorFamily.ext hm.symm hHi
  · rw [functorSpace.homEquiv_comp_push, Equiv.apply_symm_apply]
    exact FunctorFamily.ext rfl hHt

end Push

end ComplementaryLemmas

end
