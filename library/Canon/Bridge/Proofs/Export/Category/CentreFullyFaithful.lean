import Canon.Bridge.Proofs.Export.Category.CopowerSemisimple
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.EvaluationCentre

/-!
# Functors on a product which restrict to the functor of pairs

For a non-degenerate braided fusion category in the ind-completed sense every functor from the
product with the braiding reverse to the centre which restricts on pairs to the functor of pairs
is bijective on morphisms of compact objects. No additivity of the functor is assumed: on sums of
pure tensors of morphisms it is forced by the restriction to pairs. The field is algebraically
closed, of any characteristic.
-/

open CategoryTheory Limits MonoidalCategory

namespace Export.CentreFullyFaithful

universe w

section

variable {A A' P E : Type*} [Category A] [Preadditive A] [HasFiniteBiproducts A] [Category A']
  [Preadditive A'] [HasFiniteBiproducts A'] [Category P] [Preadditive P] [Category E]
  [Preadditive E] (B : A × A' ⥤ P)

/-- A functor on pairs is additive in each variable on morphisms. -/
structure IsBiadditive : Prop where
  add_left : ∀ {m m' : A} {n n' : A'} (f f' : m ⟶ m') (g : n ⟶ n'),
    B.map (Prod.mkHom (f + f') g) = B.map (Prod.mkHom f g) + B.map (Prod.mkHom f' g)
  add_right : ∀ {m m' : A} {n n' : A'} (f : m ⟶ m') (g g' : n ⟶ n'),
    B.map (Prod.mkHom f (g + g')) = B.map (Prod.mkHom f g) + B.map (Prod.mkHom f g')

variable {B}

/-- The action on morphisms of a biadditive functor on pairs, as a biadditive map. -/
def IsBiadditive.mapHom (hB : IsBiadditive B) (m m' : A) (n n' : A') :
    (m ⟶ m') →+ (n ⟶ n') →+ (B.obj (m, n) ⟶ B.obj (m', n')) :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g => B.map (Prod.mkHom f g))
    (fun g g' => hB.add_right f g g')) (fun f f' => AddMonoidHom.ext fun g => hB.add_left f f' g)

/-- A functor whose composite with a biadditive functor on pairs is biadditive sends a sum of
pure tensors of morphisms to the sum of their values. -/
theorem map_sum (hB : IsBiadditive B) (G : P ⥤ E) (hG : IsBiadditive (B ⋙ G)) {m m' : A}
    {n n' : A'} {r : ℕ} (a : Fin r → (m ⟶ m')) (b : Fin r → (n ⟶ n')) :
    G.map (∑ i, B.map (Prod.mkHom (a i) (b i))) =
      ∑ i, G.map (B.map (Prod.mkHom (a i) (b i))) := by
  classical
  let S : A := ⨁ fun _ : Fin r => m'
  let T : A' := ⨁ fun _ : Fin r => n'
  let p : Fin r → (S ⟶ m') := biproduct.π fun _ => m'
  let q : Fin r → (T ⟶ n') := biproduct.π fun _ => n'
  let ip : Fin r → (m' ⟶ S) := biproduct.ι fun _ => m'
  let iq : Fin r → (n' ⟶ T) := biproduct.ι fun _ => n'
  let N : B.obj (S, T) ⟶ B.obj (m', n') := ∑ i, B.map (Prod.mkHom (p i) (q i))
  have hG0 : ∀ {m m' : A} {n n' : A'}, G.map (0 : B.obj (m, n) ⟶ B.obj (m', n')) = 0 := by
    intro m m' n n'
    have h1 := (hB.mapHom m m' n n').map_zero
    have h2 := congrArg G.map (DFunLike.congr_fun h1 (0 : n ⟶ n'))
    exact h2.symm.trans (DFunLike.congr_fun (hG.mapHom m m' n n').map_zero (0 : n ⟶ n'))
  have hunit : ∀ i j, B.map (Prod.mkHom (ip i) (iq j)) ≫ N =
      if i = j then 𝟙 _ else 0 := by
    intro i j
    rw [Preadditive.comp_sum]
    have hterm : ∀ l, B.map (Prod.mkHom (ip i) (iq j)) ≫ B.map (Prod.mkHom (p l) (q l)) =
        hB.mapHom m' m' n' n' (ip i ≫ p l) (iq j ≫ q l) := fun l =>
      (B.map_comp (Prod.mkHom (ip i) (iq j)) (Prod.mkHom (p l) (q l))).symm
    simp only [hterm]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [ip, p, biproduct.ι_π_ne _ (Ne.symm hl)])
      (by simp)]
    split_ifs with hij
    · subst hij
      simp only [ip, p, iq, q, biproduct.ι_π_self]
      exact B.map_id (m', n')
    · simp [iq, q, biproduct.ι_π_ne _ (Ne.symm hij)]
  have hN : G.map N = ∑ i, G.map (B.map (Prod.mkHom (p i) (q i))) := by
    have hone : ∑ i, ∑ j, hG.mapHom S S T T (p i ≫ ip i) (q j ≫ iq j) = 𝟙 _ := by
      refine Eq.trans ?_ ((B ⋙ G).map_id (S, T))
      have hs : ∑ i, p i ≫ ip i = 𝟙 S := biproduct.total
      have ht : ∑ j, q j ≫ iq j = 𝟙 T := biproduct.total
      calc ∑ i, ∑ j, hG.mapHom S S T T (p i ≫ ip i) (q j ≫ iq j)
          = hG.mapHom S S T T (∑ i, p i ≫ ip i) (∑ j, q j ≫ iq j) := by
            simp only [_root_.map_sum, AddMonoidHom.finsetSum_apply]
            exact Finset.sum_comm
        _ = _ := by rw [hs, ht]; rfl
    have hterm : ∀ i j, hG.mapHom S S T T (p i ≫ ip i) (q j ≫ iq j) ≫ G.map N =
        if i = j then G.map (B.map (Prod.mkHom (p i) (q j))) else 0 := fun i j => by
      have h1 : hG.mapHom S S T T (p i ≫ ip i) (q j ≫ iq j) =
          G.map (B.map (Prod.mkHom (p i) (q j))) ≫ G.map (B.map (Prod.mkHom (ip i) (iq j))) :=
        (B ⋙ G).map_comp (Prod.mkHom (p i) (q j)) (Prod.mkHom (ip i) (iq j))
      rw [h1, Category.assoc, ← G.map_comp, hunit]
      split_ifs
      · exact (congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)
      · rw [hG0, comp_zero]
    calc G.map N = (∑ i, ∑ j, hG.mapHom S S T T (p i ≫ ip i) (q j ≫ iq j)) ≫ G.map N := by
          rw [hone]; exact (Category.id_comp _).symm
      _ = _ := by simp [Preadditive.sum_comp, hterm]
  have hab : ∀ i, B.map (Prod.mkHom (biproduct.lift a) (biproduct.lift b)) ≫
      B.map (Prod.mkHom (p i) (q i)) = B.map (Prod.mkHom (a i) (b i)) := fun i => by
    rw [← B.map_comp]
    exact congrArg B.map (Prod.ext (biproduct.lift_π a i) (biproduct.lift_π b i))
  have hsplit : ∑ i, B.map (Prod.mkHom (a i) (b i)) =
      B.map (Prod.mkHom (biproduct.lift a) (biproduct.lift b)) ≫ N := by
    rw [Preadditive.comp_sum]
    exact (Finset.sum_congr rfl fun i _ => hab i).symm
  rw [hsplit, G.map_comp, hN, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← G.map_comp, hab]

end

section

open Canon

variable {k : Type w} [Field k] [IsAlgClosed k]
  {A P : BraidedTensorCat.{w, w, w + 1} k} (π : BraidedTensorCatProduct A A.rev P)
  (hA : A.IsBraidedFusion)

include π hA in
/-- The product is the ind-completion of a finite semisimple category. -/
theorem exists_isIndFiniteSemisimple_product :
    ∃ iP : IsAbelianCategory P.carrier,
      letI := iP.abelian
      IsIndFiniteSemisimple k P.carrier := by
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := A.carrier)
  exact CopowerSemisimple.exists_isIndFiniteSemisimple π.isDeligneKellyProduct

include hA in
/-- The identity of a compact object of the product is a finite sum of composites through pure
tensors of simple objects. -/
theorem exists_pure_decomposition (p : P.carrier) [IsFinitelyPresentable.{w} p] :
    ∃ (ι : Type w) (_ : Fintype ι) (s t : ι → A.carrier)
      (_ : ∀ i, Simple (s i) ∧ Simple (t i))
      (a : ∀ i, p ⟶ π.box.obj (s i, t i)) (b : ∀ i, π.box.obj (s i, t i) ⟶ p),
      ∑ i, a i ≫ b i = 𝟙 p := by
  obtain ⟨iP, hP⟩ := exists_isIndFiniteSemisimple_product π hA
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  let _ := iP.abelian
  obtain ⟨ι, _, S, hS, a, b, hab⟩ := IsIndFiniteSemisimple.exists_simple_decomposition k p
  choose s t hs ht e using fun i ↦
    have := hS i
    π.isDeligneKellyProduct.exists_iso_simple_obj (S i)
  refine ⟨ι, inferInstance, s, t, fun i ↦ ⟨hs i, ht i⟩, fun i ↦ a i ≫ (e i).some.hom,
    fun i ↦ (e i).some.inv ≫ b i, ?_⟩
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hab
  exact (Category.assoc _ _ _).trans (congrArg (a i ≫ ·) ((e i).some.hom_inv_id_assoc (b i)))

include hA in
/-- A functor that is the functor of pairs on pure tensors kills no nonzero morphism of compact
objects. -/
theorem eq_zero_of_map_eq_zero {H : P.carrier ⥤ Canon.DrinfeldCenter A.carrier}
    (θ : π.box ⋙ H ≅ (CentralAlgebra.id A).pairFunctor) {p q : P.carrier}
    [IsFinitelyPresentable.{w} p] [IsFinitelyPresentable.{w} q] (f : p ⟶ q)
    (hf : (H.map f).f = 0) : f = 0 := by
  obtain ⟨iP, hP⟩ := exists_isIndFiniteSemisimple_product π hA
  obtain ⟨ι, _, s, t, hst, a, b, hab⟩ := exists_pure_decomposition π hA p
  obtain ⟨κ, _, s', t', hst', a', b', hab'⟩ := exists_pure_decomposition π hA q
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  let _ := iP.abelian
  rw [← Category.id_comp f, ← Category.comp_id f, ← hab, ← hab']
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  suffices h : b i ≫ f ≫ a' j = 0 by
    rw [reassoc_of% h, zero_comp, comp_zero]
  by_contra hne
  have := (hst i).1
  have := (hst i).2
  have := (hst' j).1
  have := (hst' j).2
  have : Simple (π.box.obj (s i, t i)) := π.isDeligneKellyProduct.simple_obj (s i) (t i)
  have : Simple (π.box.obj (s' j, t' j)) := π.isDeligneKellyProduct.simple_obj (s' j) (t' j)
  have := isIso_of_hom_simple hne
  have h1 : (H.map (b i ≫ f ≫ a' j)).f = 0 := by
    simp only [Functor.map_comp, DrinfeldCenter.comp_f, hf, zero_comp, comp_zero]
  have h2 : IsIso (H.map (b i ≫ f ≫ a' j)).f :=
    inferInstanceAs (IsIso ((H ⋙ DrinfeldCenter.forget A.carrier).map (b i ≫ f ≫ a' j)))
  have hz : IsZero (H.obj (π.box.obj (s i, t i))).1 := by
    refine (IsZero.iff_id_eq_zero _).2 ((@cancel_mono _ _ _ _ _ (H.map (b i ≫ f ≫ a' j)).f
      inferInstance _ _).1 ?_)
    rw [Category.id_comp, zero_comp, h1]
  have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) (s i) ‹_›
  exact IsIndFusionCategory.not_isZero_tensor k (Simple.not_isZero (s i))
    (Simple.not_isZero (t i))
    (hz.of_iso ((DrinfeldCenter.forget A.carrier).mapIso (θ.app (s i, t i))).symm)

end

open Canon in
/-- For a non-degenerate braided fusion category every functor that is the functor of pairs on pure
tensors is bijective on morphisms of compact objects of the product. -/
theorem bijective_map {k : Type w} [Field k] [IsAlgClosed k]
    {A P : BraidedTensorCat.{w, w, w + 1} k} (π : BraidedTensorCatProduct A A.rev P)
    (hA : A.IsBraidedFusion) (hN : A.IsNondegenerate)
    {H : P.carrier ⥤ Canon.DrinfeldCenter A.carrier}
    (θ : π.box ⋙ H ≅ (CentralAlgebra.id A).pairFunctor) (x y : P.carrier)
    [IsFinitelyPresentable.{w} x] [IsFinitelyPresentable.{w} y] :
    Function.Bijective fun f : x ⟶ y => H.map f := by
  obtain ⟨iP, hP⟩ := exists_isIndFiniteSemisimple_product π hA
  have hA' := hA
  obtain ⟨iA, hfA⟩ := hA'
  let _ := iA.abelian
  let _ := iP.abelian
  have := Abelian.hasFiniteBiproducts (C := A.carrier)
  have hbil := π.isDeligneKellyProduct.isCocontinuousBilinear
  have hbox : ∀ {m m' n n' : A.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      π.box.map (Prod.mkHom f g) =
        ((Functor.curry.obj π.box).map f).app n ≫ ((Functor.curry.obj π.box).obj m').map g :=
    fun f g => by
      refine Eq.trans ?_ (π.box.map_comp _ _)
      exact congrArg π.box.map (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)
  have hB : IsBiadditive π.box :=
    { add_left := fun {m m' n n'} f f' g => by
        have := (hbil.cocontinuousLinear_right n).additive
        simp only [hbox]
        rw [show ((Functor.curry.obj π.box).map (f + f')).app n = _ from
          ((Functor.curry.obj π.box).flip.obj n).map_add, Preadditive.add_comp]
        rfl
      add_right := fun {m m' n n'} f g g' => by
        have := (hbil.cocontinuousLinear_left m').additive
        simp only [hbox, ((Functor.curry.obj π.box).obj m').map_add, Preadditive.comp_add] }
  let G : P.carrier ⥤ A.carrier := H ⋙ Canon.DrinfeldCenter.forget A.carrier
  let e : ∀ m n : A.carrier, G.obj (π.box.obj (m, n)) ≅
      MonoidalCategory.tensorObj (C := A.carrier) m n :=
    fun m n => (Functor.isoWhiskerRight θ (Canon.DrinfeldCenter.forget A.carrier)).app (m, n)
  have hθ : ∀ {m m' n n' : A.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      G.map (π.box.map (Prod.mkHom f g)) =
        (e m n).hom ≫ MonoidalCategory.tensorHom (C := A.carrier) f g ≫ (e m' n').inv :=
    fun {m m' n n'} f g => by
    refine ((Iso.eq_comp_inv (e m' n')).2
      ((Functor.isoWhiskerRight θ (Canon.DrinfeldCenter.forget A.carrier)).hom.naturality
        (Prod.mkHom f g))).trans ?_
    exact Category.assoc _ _ _
  have hG : IsBiadditive (π.box ⋙ G) :=
    { add_left := fun {m m' : A.carrier} {n n' : A.carrier} f f' g => by
        simp only [Functor.comp_map, hθ, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
          Preadditive.comp_add]
      add_right := fun {m m' : A.carrier} {n n' : A.carrier} f g g' => by
        simp only [Functor.comp_map, hθ, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
          Preadditive.comp_add] }
  have : IsLocallyPresentable.{w} A.carrier := A.isLocallyPresentable
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := A.carrier)
  have hrep : ∀ {m m' n n' : A.carrier} [IsFinitelyPresentable.{w} n]
      [IsFinitelyPresentable.{w} n'] (e : π.box.obj (m, n) ⟶ π.box.obj (m', n')),
      ∃ (r : ℕ) (a : Fin r → (m ⟶ m')) (b : Fin r → (n ⟶ n')),
        e = ∑ i, π.box.map (Prod.mkHom (a i) (b i)) := fun {m m' n n'} _ _ e => by
    obtain ⟨r, a, b, he⟩ :=
      π.isDeligneKellyProduct.exists_eq_sum (n := n) (n' := n') (m := m) (m' := m') e
    exact ⟨r, a, b, he.trans (Finset.sum_congr rfl fun i _ => (hbox (a i) (b i)).symm)⟩
  have hadd : ∀ {m m' n n' : A.carrier} [IsFinitelyPresentable.{w} n]
      [IsFinitelyPresentable.{w} n'] (e e' : π.box.obj (m, n) ⟶ π.box.obj (m', n')),
      G.map (e + e') = G.map e + G.map e' := by
    intro m m' n n' _ _ e e'
    obtain ⟨r, a, b, rfl⟩ := hrep e
    obtain ⟨r', a', b', rfl⟩ := hrep e'
    have h : ∑ i, π.box.map (Prod.mkHom (Fin.append a a' i) (Fin.append b b' i)) =
        ∑ i, π.box.map (Prod.mkHom (a i) (b i)) + ∑ i, π.box.map (Prod.mkHom (a' i) (b' i)) := by
      simp [Fin.sum_univ_add]
    rw [← h, map_sum hB G hG, map_sum hB G hG, map_sum hB G hG]
    simp [Fin.sum_univ_add]
  have hex : ∀ (p : P.carrier) [IsFinitelyPresentable.{w} p], ∃ (S T : A.carrier),
      IsFinitelyPresentable.{w} S ∧ IsFinitelyPresentable.{w} T ∧
        ∃ (a : p ⟶ π.box.obj (S, T)) (b : π.box.obj (S, T) ⟶ p), a ≫ b = 𝟙 p := by
    intro p _
    classical
    obtain ⟨ι, _, s, t, hst, a, b, hab⟩ := exists_pure_decomposition π hA p
    have hfp := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) (M := A.carrier)
    let e := Fintype.equivFin ι
    let fs : ULift.{w} (Fin (Fintype.card ι)) → A.carrier := fun n => s (e.symm n.down)
    let ft : ULift.{w} (Fin (Fintype.card ι)) → A.carrier := fun n => t (e.symm n.down)
    refine ⟨⨁ fs, ⨁ ft,
      isFinitelyPresentable_of_cofan (biproduct.isColimit fs) fun n => hfp _ (hst _).1,
      isFinitelyPresentable_of_cofan (biproduct.isColimit ft) fun n => hfp _ (hst _).2,
      ∑ n : ULift.{w} (Fin (Fintype.card ι)),
        a (e.symm n.down) ≫ π.box.map (Prod.mkHom (biproduct.ι fs n) (biproduct.ι ft n)),
      ∑ n : ULift.{w} (Fin (Fintype.card ι)),
        π.box.map (Prod.mkHom (biproduct.π fs n) (biproduct.π ft n)) ≫ b (e.symm n.down), ?_⟩
    rw [Preadditive.sum_comp, ← hab]
    refine Fintype.sum_equiv (Equiv.ulift.trans e.symm) _ _ fun n => ?_
    have hterm : ∀ l, π.box.map (Prod.mkHom (biproduct.ι fs n) (biproduct.ι ft n)) ≫
        π.box.map (Prod.mkHom (biproduct.π fs l) (biproduct.π ft l)) =
          hB.mapHom _ _ _ _ (biproduct.ι fs n ≫ biproduct.π fs l)
            (biproduct.ι ft n ≫ biproduct.π ft l) := fun l => (π.box.map_comp _ _).symm
    rw [Preadditive.comp_sum, Finset.sum_eq_single n (fun l _ hl => by
      rw [Category.assoc, reassoc_of% (hterm l), biproduct.ι_π_ne _ (Ne.symm hl)]
      simp) (by simp)]
    rw [Category.assoc, reassoc_of% (hterm n), biproduct.ι_π_self, biproduct.ι_π_self]
    exact congrArg (a _ ≫ ·) ((congrArg (· ≫ _) (π.box.map_id _)).trans (Category.id_comp _))
  obtain ⟨S, T, hS, hT, a, b, hab⟩ := hex x
  obtain ⟨S', T', hS', hT', a', b', hab'⟩ := hex y
  have hfac : ∀ f : x ⟶ y, G.map f = G.map a ≫ G.map (b ≫ f ≫ a') ≫ G.map b' := fun f => by
    rw [← G.map_comp, ← G.map_comp]
    simp [hab', reassoc_of% hab]
  have hGadd : ∀ f f' : x ⟶ y, G.map (f + f') = G.map f + G.map f' := fun f f' => by
    rw [hfac, hfac f, hfac f']
    simp [hadd, Preadditive.comp_add, Preadditive.add_comp]
  refine ⟨fun f f' e => sub_eq_zero.1 (eq_zero_of_map_eq_zero π hA θ _ ?_), fun g => ?_⟩
  · change G.map (f - f') = 0
    have h := hGadd (f - f') f'
    rw [sub_add_cancel, show G.map f' = G.map f from congrArg (fun m => m.f) e.symm,
      right_eq_add] at h
    exact h
  let gg := (θ.inv.app (S, T)) ≫ (H.map b ≫ g ≫ H.map a') ≫ θ.hom.app (S', T')
  let g' : G.obj x ⟶ G.obj y := g.f
  let u' : MonoidalCategory.tensorObj (C := A.carrier) S T ⟶
      MonoidalCategory.tensorObj (C := A.carrier) S' T' :=
    (e S T).inv ≫ (G.map b ≫ g' ≫ G.map a') ≫ (e S' T').hom
  have hmem : u' ∈ Submodule.span k {h | ∃ (ψ : S ⟶ S') (ψ' : T ⟶ T'),
      MonoidalCategory.tensorHom (C := A.carrier) ψ ψ' = h} :=
    IsIndFusionCategory.mem_span_tensorHom_of_compact k hN hS hT hS' hT' gg
  let Φ : Submodule k (MonoidalCategory.tensorObj (C := A.carrier) S T ⟶
      MonoidalCategory.tensorObj (C := A.carrier) S' T') :=
    { carrier := {u | ∃ φ, G.map φ = (e S T).hom ≫ u ≫ (e S' T').inv}
      add_mem' := by
        rintro _ _ ⟨φ, hφ⟩ ⟨φ', hφ'⟩
        exact ⟨φ + φ', by rw [hadd, hφ, hφ']; simp [Preadditive.comp_add, Preadditive.add_comp]⟩
      zero_mem' := ⟨π.box.map (Prod.mkHom 0 0), by simp [hθ]⟩
      smul_mem' := by
        rintro c _ ⟨φ, hφ⟩
        obtain ⟨r, u, v, rfl⟩ := hrep φ
        refine ⟨∑ i, π.box.map (Prod.mkHom (c • u i) (v i)), ?_⟩
        rw [map_sum hB G hG] at hφ ⊢
        rw [Linear.smul_comp, Linear.comp_smul, ← hφ, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          simp [hθ, MonoidalLinear.smul_whiskerRight, tensorHom_def] }
  obtain ⟨φ, hφ⟩ : u' ∈ Φ := Submodule.span_le.2 (by
    rintro _ ⟨ψ, ψ', rfl⟩
    exact ⟨π.box.map (Prod.mkHom ψ ψ'), hθ ψ ψ'⟩) hmem
  refine ⟨a ≫ φ ≫ b', Canon.DrinfeldCenter.hom_ext ?_⟩
  change G.map (a ≫ φ ≫ b') = g'
  have hφ' : G.map φ = G.map b ≫ g' ≫ G.map a' := by
    rw [hφ]
    simp [u']
  rw [G.map_comp, G.map_comp, hφ']
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, hab, G.map_id, Category.id_comp, ← G.map_comp, hab', G.map_id,
    Category.comp_id]

end Export.CentreFullyFaithful
