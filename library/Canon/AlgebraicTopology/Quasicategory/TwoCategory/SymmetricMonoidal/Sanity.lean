import Canon.AlgebraicTopology.Quasicategory.TwoCategory.SymmetricMonoidal
import Canon.Lemmas.ComplementaryLemmas.CategoricalEquivalence
import Canon.Lemmas.ComplementaryLemmas.CommaObject.Equivalence
import Canon.Lemmas.ComplementaryLemmas.CommaObject.Vertex
import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.InfinityTwo.MonoidChainNerve

section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory Published2

open CategoryTheory.FinPointed SSet CategoryTheory.SimplicialObject

namespace CategoryTheory.TwoCategorySymmetricMonoidal.Sanity

variable {C C₁ C₂ C₃ : SSet.{u}}

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id (e : C _⦋1⦌) : IsCocartesianEdge (𝟙 C) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id _ }⟩⟩

/-- The identity functor is right-lax symmetric monoidal. -/
theorem isRightLax_id (q : C ⟶ finPointedNerve) : IsRightLaxSymmetricMonoidalFunctor q q (𝟙 C) :=
  ⟨Category.id_comp q, fun _ _ hc => hc⟩

/-- The structure map `q : C^{⊗,Fin∗} → Fin∗` is right-lax to the unit `𝟙 : Fin∗ → Fin∗`. -/
theorem isRightLax_structureMap (q : C ⟶ finPointedNerve) :
    IsRightLaxSymmetricMonoidalFunctor q (𝟙 _) q :=
  ⟨Category.comp_id q, fun _ _ _ => isCocartesianEdge_id _⟩

/-- A composite of right-lax symmetric monoidal functors is right-lax. -/
theorem isRightLax_comp {q₁ : C₁ ⟶ finPointedNerve} {q₂ : C₂ ⟶ finPointedNerve}
    {q₃ : C₃ ⟶ finPointedNerve} {F : C₁ ⟶ C₂} {G : C₂ ⟶ C₃}
    (hF : IsRightLaxSymmetricMonoidalFunctor q₁ q₂ F)
    (hG : IsRightLaxSymmetricMonoidalFunctor q₂ q₃ G) :
    IsRightLaxSymmetricMonoidalFunctor q₁ q₃ (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he hc => by
    have hq : q₂.app _ (F.app _ e) = q₁.app _ e := by rw [← NatTrans.comp_app_apply, hF.1]
    exact hG.2 (F.app _ e) (by rw [hq]; exact he) (hF.2 e he hc)⟩

variable {E : SimplicialObject SSet.{u}}

/-- Degenerate case (the unit algebra of `∗`): `𝟙 : ∗ → ∗` is a commutative algebra object,
with no hypothesis on `toInfinityTwo N(Fin∗)`: the definition asks no fibrancy of it.
The name keeps its `_iff` from the statement as it stood while the definition bore two fibrancy
conjuncts: `… ↔ (toInfinityTwo N(Fin∗)).IsJoyalReedyFibrant`. That fibrancy is not proved here. -/
theorem isCommAlgebraObject_id_iff :
    IsCommAlgebraObject (𝟙 (toInfinityTwo finPointedNerve.{u})) (𝟙 _) :=
  ⟨Category.id_comp _, fun _ _ hc => hc⟩

/-- `J[0]` has one simplex in each degree. -/
instance (n : SimplexCategoryᵒᵖ) : Unique ((codiscreteSimplex.{u}.obj ⦋0⦌).obj n) :=
  letI : Unique (ULift.{u} (Fin 1)) :=
    ⟨⟨⟨0⟩⟩, fun ⟨_⟩ => congrArg ULift.up (Subsingleton.elim _ _)⟩
  @Equiv.unique _ (Fin (n.unop.len + 1) → ULift.{u} (Fin 1)) Pi.unique Codiscrete.equivFun

/-- The map `A ⟶ J[0]`. -/
def toCodiscreteZero (A : SSet.{u}) : A ⟶ codiscreteSimplex.obj ⦋0⦌ where
  app _ := TypeCat.ofHom fun _ => default
  naturality _ _ _ := by ext; exact Subsingleton.elim _ _

/-- Maps into `J[0]` are equal. -/
theorem codiscreteZero_hom_ext {A : SSet.{u}} (f g : A ⟶ codiscreteSimplex.obj ⦋0⦌) : f = g := by
  ext; exact Subsingleton.elim _ _

/-- `A × J[0] ≅ A` via the first projection. -/
theorem fst_lift_toCodiscreteZero (A : SSet.{u}) :
    fst A (codiscreteSimplex.obj ⦋0⦌) ≫ lift (𝟙 A) (toCodiscreteZero A) = 𝟙 _ := by
  ext1
  · simp only [comp_lift, Category.comp_id, lift_fst, Category.id_comp]
  · exact codiscreteZero_hom_ext _ _

/-- `k`-simplices of the first row of `toInfinityTwo C` are `k`-simplices of `C`. -/
noncomputable def firstRowEquiv (C : SSet.{u}) (k : SimplexCategory) :
    (SSet.stdSimplex.obj k ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ C) ≃ C.obj (op k) where
  toFun α := SSet.yonedaEquiv (lift (𝟙 _) (toCodiscreteZero _) ≫ α)
  invFun c := fst _ _ ≫ SSet.yonedaEquiv.symm c
  left_inv α := by
    simp only [Equiv.symm_apply_apply, ← Category.assoc, fst_lift_toCodiscreteZero,
      Category.id_comp]
  right_inv c := by simp only [lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- The first row of `toInfinityTwo C` is `C`, by restriction to `Δ[n] × {0}`. -/
noncomputable def firstRowToInfinityTwoIso (C : SSet.{u}) :
    firstRowFunctor.obj (toInfinityTwo C) ≅ C :=
  NatIso.ofComponents (fun n => (firstRowEquiv C n.unop).toIso)
    (fun {n m} g => by
      ext α
      change SSet.yonedaEquiv (lift (𝟙 _) (toCodiscreteZero _) ≫
        (SSet.stdSimplex.map g.unop ⊗ₘ codiscreteSimplex.map (𝟙 ⦋0⦌)) ≫ α) =
          C.map g (SSet.yonedaEquiv (lift (𝟙 _) (toCodiscreteZero _) ≫ α))
      rw [← Quiver.Hom.op_unop g, SSet.yonedaEquiv_naturality]
      congr 1)

/-- Naturality of `firstRowToInfinityTwoIso`. -/
theorem firstRowToInfinityTwoIso_hom_naturality {C D : SSet.{u}} (f : C ⟶ D) :
    firstRowFunctor.map (toInfinityTwoFunctor.map f) ≫ (firstRowToInfinityTwoIso D).hom =
      (firstRowToInfinityTwoIso C).hom ≫ f := by
  ext n α
  rfl

/-- CoCartesian edges are invariant under isomorphism of arrows. -/
theorem isCocartesianEdge_of_iso {C C' Y Y' : SSet.{u}} (i : C ≅ C') (j : Y ≅ Y') {q : C ⟶ Y}
    {q' : C' ⟶ Y'} (w : q ≫ j.hom = i.hom ≫ q') {e : C _⦋1⦌} (h : IsCocartesianEdge q e) :
    IsCocartesianEdge q' (i.hom.app _ e) := by
  intro n σ τ hσ sq
  have w' : i.inv ≫ q = q' ≫ j.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ i.inv) (τ ≫ j.inv)
    (by simp only [NatTrans.comp_app, comp_apply, hσ, Iso.hom_inv_id_app_apply])
    ⟨by rw [Category.assoc, w', ← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨CommSq.LiftStruct.mk (l.l ≫ i.hom)
    (by rw [← Category.assoc, l.fac_left, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by rw [Category.assoc, ← w, ← Category.assoc, l.fac_right, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])⟩⟩

variable (E) (s : (E _⦋0⦌) _⦋0⦌)

/-- A power with two factors is a product. -/
theorem isIso_lift_π (X : SSet.{u}) :
    IsIso (lift (Pi.π (fun _ : Fin 2 => X) 0) (Pi.π (fun _ : Fin 2 => X) 1)) := by
  refine ⟨Pi.lift (Fin.cons (fst X X) fun _ => snd X X), Pi.hom_ext _ _ fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · ext1 <;> simp

/-- The two objects of a 1-morphism. -/
theorem seqObjects_one : (ComplementaryLemmas.seqObjects E).app (op ⦋1⦌) ≫
    lift (Pi.π (fun _ : Fin 2 => E _⦋0⦌) 0) (Pi.π (fun _ : Fin 2 => E _⦋0⦌) 1) =
      lift (E.δ 1) (E.δ 0) :=
  (comp_lift _ _ _).trans (congrArg₂ lift
    ((Pi.lift_π _ _).trans (congrArg (fun f => E.map f.op) SimplexCategory.δ_one_eq_const.symm))
    ((Pi.lift_π _ _).trans (congrArg (fun f => E.map f.op) SimplexCategory.δ_zero_eq_const.symm)))

/-- The constant pair of objects. -/
theorem constObjects_one : (ComplementaryLemmas.constObjects s).app (op ⦋1⦌) ≫
    lift (Pi.π (fun _ : Fin 2 => E _⦋0⦌) 0) (Pi.π (fun _ : Fin 2 => E _⦋0⦌) 1) =
      lift (SSet.yonedaEquiv.symm s) (SSet.yonedaEquiv.symm s) :=
  (comp_lift _ _ _).trans (congrArg₂ lift (Pi.lift_π _ _) (Pi.lift_π _ _))

/-- **Endomorphisms.** The value at `[1]` is the (∞,1)-category of 1-morphisms from `s` to `s`. -/
theorem exists_iso_homCategory : ∃ e : (E.endMonoid s) _⦋1⦌ ≅ E.homCategory s s,
    e.hom ≫ CommaObject.source _ _ = (E.endMonoidι s).app (op ⦋1⦌) := by
  have h₁ := (Category.id_comp _).trans (seqObjects_one E).symm
  have h₂ := (Category.id_comp _).trans (constObjects_one E s).symm
  have hi := @ComplementaryLemmas.CommaObject.isIso_map _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ _ _
    (isIso_lift_π (E _⦋0⦌))
  exact ⟨@asIso _ _ _ _ _ hi,
    (ComplementaryLemmas.CommaObject.map_source _ _ _ h₁ h₂).trans (Category.comp_id _)⟩

/-- The factors of the power `X × ⋯ × X` with `n + 1` factors. -/
noncomputable def factor (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
    (cechNerveTerminalFrom X).obj n ⟶ X :=
  Pi.π (fun _ => X) i

/-- Maps into a power are equal when their factors are. -/
theorem factor_hom_ext {X T : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    {f g : T ⟶ (cechNerveTerminalFrom X).obj n} (h : ∀ i, f ≫ factor X n i = g ≫ factor X n i) :
    f = g :=
  Pi.hom_ext _ _ h

/-- The objects of a string of composable 1-morphisms. -/
@[reassoc]
theorem seqObjects_factor (E : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (i : Fin (n.unop.len + 1)) : (ComplementaryLemmas.seqObjects E).app n ≫ factor _ n i =
      E.map (SimplexCategory.const ⦋0⦌ n.unop i).op :=
  Pi.lift_π _ _

/-- The factors of the constant point. -/
@[reassoc]
theorem constObjects_factor {X : SSet.{u}} (s : X _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (i : Fin (n.unop.len + 1)) : (ComplementaryLemmas.constObjects s).app n ≫ factor _ n i =
      SSet.yonedaEquiv.symm s :=
  Pi.lift_π _ _

/-- **Invariance.** An equivalence of (∞,2)-categories gives an equivalence of the monoidal
(∞,1)-categories of endomorphisms of an object and of its image. -/
theorem exists_levelwiseCatEquiv_endMonoid {E E' : SimplicialObject SSet.{u}}
    (hE : E.IsInfinityTwoCategory) (hE' : E'.IsInfinityTwoCategory) (F : E ⟶ E')
    (hF : levelwiseCatEquiv F) (s : (E _⦋0⦌) _⦋0⦌) :
    ∃ G : E.endMonoid s ⟶ E'.endMonoid ((F.app (op ⦋0⦌)).app (op ⦋0⦌) s),
      levelwiseCatEquiv G ∧ G ≫ E'.endMonoidι _ = E.endMonoidι s ≫ F := by
  let b : cechNerveTerminalFrom (E _⦋0⦌) ⟶ cechNerveTerminalFrom (E' _⦋0⦌) :=
    { app _ := Limits.Pi.map fun _ => F.app (op ⦋0⦌)
      naturality _ _ _ := Pi.hom_ext _ _ fun i => by simp [cechNerveTerminalFrom] }
  have hb (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
      b.app n ≫ factor _ n i = factor _ n i ≫ F.app (op ⦋0⦌) :=
    Limits.Pi.map_π (fun _ : Fin (n.unop.len + 1) => F.app (op ⦋0⦌)) i
  have h₁ : F ≫ ComplementaryLemmas.seqObjects E' = ComplementaryLemmas.seqObjects E ≫ b :=
    NatTrans.ext (funext fun n => factor_hom_ext fun i => by
      simp [seqObjects_factor, seqObjects_factor_assoc, hb])
  have h₂ : 𝟙 _ ≫ ComplementaryLemmas.constObjects ((F.app (op ⦋0⦌)).app (op ⦋0⦌) s) =
      ComplementaryLemmas.constObjects s ≫ b :=
    NatTrans.ext (funext fun n => factor_hom_ext fun i => by
      simp [constObjects_factor, constObjects_factor_assoc, hb])
  let G (n : SimplexCategoryᵒᵖ) : (E.endMonoid s).obj n ⟶ (E'.endMonoid _).obj n :=
    CommaObject.map (F.app n) (𝟙 _) (b.app n) (NatTrans.congr_app h₁ n) (NatTrans.congr_app h₂ n)
  have hG (n : SimplexCategoryᵒᵖ) : InfinityCat.IsEquivalence (G n) := by
    have : KanComplex (Δ[0] : SSet.{u}) := HigherCat.kanComplex_stdSimplex_zero
    have : Quasicategory (Δ[0] : SSet.{u}) := inferInstance
    have hF' (n : SimplexCategoryᵒᵖ) : InfinityCat.IsEquivalence (F.app n) :=
      have := hE.quasicategory n
      have := hE'.quasicategory n
      ComplementaryLemmas.isCategoricalEquivalence_iff_isEquivalence.1 (hF n)
    exact ComplementaryLemmas.CommaObject.isEquivalence_map (hF' n)
      (InfinityCat.isEquivalence_of_isIso (𝟙 Δ[0]))
      (InfinityCat.isEquivalence_piMap _ fun _ => hF' _) _ _
  refine ⟨{ app := G, naturality := fun n m θ => ?_ }, fun n => ?_, ?_⟩
  · have k₁ := (ComplementaryLemmas.seqObjects E').naturality θ
    have k₂ := (ComplementaryLemmas.constObjects ((F.app (op ⦋0⦌)).app (op ⦋0⦌) s)).naturality θ
    exact (ComplementaryLemmas.CommaObject.map_comp _ _ _ ((ComplementaryLemmas.seqObjects E).naturality θ)
      ((ComplementaryLemmas.constObjects s).naturality θ) _ _ _ (NatTrans.congr_app h₁ m)
      (NatTrans.congr_app h₂ m) (F.naturality θ).symm rfl (b.naturality θ).symm
      (CommSq.horiz_comp ⟨NatTrans.congr_app h₁ n⟩ ⟨k₁⟩).w
      (CommSq.horiz_comp ⟨NatTrans.congr_app h₂ n⟩ ⟨k₂⟩).w).symm.trans
      (ComplementaryLemmas.CommaObject.map_comp _ _ _ _ _ _ _ _ k₁ k₂ rfl rfl rfl _ _)
  · have := (hG n).1
    have := (hG n).2.1
    exact ComplementaryLemmas.isCategoricalEquivalence_iff_isEquivalence.2 (hG n)
  · exact NatTrans.ext (funext fun n => ComplementaryLemmas.CommaObject.map_source _ _ _
      (NatTrans.congr_app h₁ n) (NatTrans.congr_app h₂ n))

/-- **Objects.** A string of `n` composable 1-morphisms is an object of the value at `[n]`, with
suitable paths, exactly if there is a path from each of its `n + 1` objects to `s`. -/
theorem exists_endMonoidι_eq_iff (n : SimplexCategoryᵒᵖ) (σ : (E.obj n) _⦋0⦌) :
    (∃ x, ((E.endMonoidι s).app n).app (op ⦋0⦌) x = σ) ↔ ∀ i : Fin (n.unop.len + 1),
      Nonempty (Edge ((E.map (SimplexCategory.const ⦋0⦌ n.unop i).op).app (op ⦋0⦌) σ) s) := by
  let y : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have h := (ComplementaryLemmas.CommaObject.exists_vertex_iff ((ComplementaryLemmas.seqObjects E).app n)
    ((ComplementaryLemmas.constObjects s).app n) σ y).trans (ComplementaryLemmas.nonempty_edge_pi_iff _ _)
  have h₁ (i : Fin (n.unop.len + 1)) : (factor (E _⦋0⦌) n i).app (op ⦋0⦌)
      (((ComplementaryLemmas.seqObjects E).app n).app (op ⦋0⦌) σ) =
        (E.map (SimplexCategory.const ⦋0⦌ n.unop i).op).app (op ⦋0⦌) σ :=
    congrArg (fun f : E.obj n ⟶ E _⦋0⦌ => f.app (op ⦋0⦌) σ) (seqObjects_factor E n i)
  have h₂ (i : Fin (n.unop.len + 1)) : (factor (E _⦋0⦌) n i).app (op ⦋0⦌)
      (((ComplementaryLemmas.constObjects s).app n).app (op ⦋0⦌) y) = s :=
    (congrArg (fun f : Δ[0] ⟶ E _⦋0⦌ => f.app (op ⦋0⦌) y) (constObjects_factor s n i)).trans
      (by simp)
  refine Iff.trans ⟨fun ⟨x, hx⟩ => ⟨x, hx, stdSimplex.obj₀Equiv.injective
    (Subsingleton.elim (α := Fin 1) _ _)⟩, fun ⟨x, hx, _⟩ => ⟨x, hx⟩⟩
      (h.trans (forall_congr' fun i => ?_))
  rw [← h₁ i]
  conv_rhs => rw [← h₂ i]
  exact Iff.rfl

/-- **One object.** If `s` is the only object of `S`, with no paths but the constant one, the
projection to `Seq•(S)` is an isomorphism: a monoidal (∞,1)-category is the monoidal
(∞,1)-category of endomorphisms of the object of its delooping. -/
theorem isIso_endMonoidι (hE : ∀ k, Subsingleton ((E _⦋0⦌).obj k)) : IsIso (E.endMonoidι s) := by
  have h (n : SimplexCategoryᵒᵖ) : IsIso ((E.endMonoidι s).app n) := by
    have h₁ : IsIso (fst (E.obj n) Δ[0]) :=
      ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _),
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _),
        lift_fst _ _⟩
    have h₂ := isIso_comma_toProd_of_unique ((ComplementaryLemmas.seqObjects E).app n)
      ((ComplementaryLemmas.constObjects s).app n)
      (fun k => ⟨fun a b => (SSet.yonedaEquiv (n := k.unop)).symm.injective
        (factor_hom_ext fun i => SSet.yonedaEquiv.injective ((hE k).elim _ _))⟩)
      (fun k => ⟨((ComplementaryLemmas.constObjects s).app n).app k (stdSimplex.const 0 0 k)⟩)
    exact IsIso.comp_isIso' h₂ h₁
  exact NatIso.isIso_of_isIso_app _

/-- **Example.** A commutative monoid `M` with a partial order that multiplication respects is a
monoidal category. The strings of its elements have one object, and they form an (∞,2)-category if
`1` is the only invertible element, as in the natural numbers. The monoidal category of
endomorphisms of the object is `M` again. -/
theorem isIso_endMonoidι_monoidChainNerve (M : Type u) [CommMonoid M] [PartialOrder M] (s) :
    IsIso ((HigherCat.monoidChainNerve M).endMonoidι s) :=
  isIso_endMonoidι _ _ (HigherCat.subsingleton_monoidChainNerve_zero_obj M)

end CategoryTheory.TwoCategorySymmetricMonoidal.Sanity

end
