import Canon.Lemmas.ChainFactorization.AlgebraTensor
import Canon.Lemmas.InfinityCat.InertDegenerate
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction

/-!
# Left modules in the algebras as bifunctors of ∞-operads

By the universal property of the tensor product of algebras, a left module in the algebras over `O`
in `V` is a bifunctor of ∞-operads from `LM` and `O` to `V` (Lurie, *Higher algebra*, 3.2.4.1 and
3.2.4.3).

## Main definitions

* `ChainFactorization.moduleBifunctors p q`: the ∞-category of bifunctors of ∞-operads from `LM` and
  `O` to `V`.

## Main results

* `ChainFactorization.exists_isIso_bifunctor`: the left modules in the algebras are isomorphic to
  it.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

/-- An isomorphism over `B` restricts to isomorphisms of the fibres. -/
theorem exists_isIso_fibre_comp {A A' B : SSet.{u}} (Φ : A ⟶ A') [IsIso Φ] {m : A' ⟶ B} {m' : A ⟶ B}
    (h : Φ ≫ m = m') (b : B _⦋0⦌) :
    ∃ ψ : (fibre m b : SSet.{u}) ⟶ (fibre m' b : SSet.{u}),
      ψ ≫ (fibre m' b).ι ≫ Φ = (fibre m b).ι ∧ IsIso ψ := by
  have hr : Subcomplex.range ((fibre m b).ι ≫ inv Φ) ≤ fibre m' b :=
    range_le_fibre _ _ _ (by rw [← h, Category.assoc, IsIso.inv_hom_id_assoc, fibre_ι_comp])
  have hr' : Subcomplex.range ((fibre m' b).ι ≫ Φ) ≤ fibre m b :=
    range_le_fibre _ _ _ (by rw [Category.assoc, h, fibre_ι_comp])
  exact ⟨Subcomplex.lift _ hr, by simp, Subcomplex.lift _ hr',
    (cancel_mono (fibre m b).ι).1 (by simp), (cancel_mono (fibre m' b).ι).1 (by simp)⟩

variable {O V : SSet.{u}} (p : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- `LM` is an ∞-category. -/
instance : Quasicategory (moduleOperad.{u} : SSet.{u}) :=
  inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))

/-- The ∞-category of bifunctors of ∞-operads from `LM` and `O` to `V`: the functors of two
variables that lie over the smash product and send each pair of inert edges to an inert edge. -/
def moduleBifunctors : ((ihom ((moduleOperad.{u} : SSet.{u}) ⊗ O)).obj V).Subcomplex :=
  fibre ((ihom _).map q) (homVertexEquiv _ NFin.{u} (smashProj moduleOperad.proj p)) ⊓
    InfinityCat.fullSubcomplex _ {x | ∀ (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) (e' : O _⦋1⦌),
      IsInertEdgeOver moduleOperad.proj e → IsInertEdgeOver p e' →
        IsInertEdgeOver q (((homVertexEquiv _ V).symm x).app _ (e, e'))}

/-- The value of a bifunctor at the module colour. -/
def moduleBifunctors.module : (moduleBifunctors p q : SSet.{u}) ⟶ (ihom O).obj V :=
  (moduleBifunctors p q).ι ≫
    (MonoidalClosed.pre (lift (SSet.const moduleOperad.module) (𝟙 O))).app V

/-- The bifunctors of a family of left modules. -/
theorem comp_bifunctor {T : SSet.{u}} (f : T ⟶ (algebraModules p q : SSet.{u})) :
    f ≫ algebraModules.bifunctor p q = curry (lift (fst _ O ▷ T) (fst _ _ ≫ snd _ O) ≫
      uncurry (f ≫ (algebraModules p q).ι) ▷ O ≫
        algebraTensor.evaluation moduleOperad.proj p q) := by
  rw [algebraModules.bifunctor, ← curry_natural_left, uncurry_natural_left, comp_whiskerRight_assoc]
  rfl

/-- The bifunctor of a left module. -/
theorem homVertexEquiv_bifunctor (M : (algebraModules p q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ V).symm ((algebraModules.bifunctor p q).app _ M) =
      (homVertexEquiv _ _).symm M.1 ▷ O ≫ algebraTensor.evaluation moduleOperad.proj p q := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (algebraModules p q).ι M
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, algebraModules.bifunctor, uncurry_curry]
  refine Eq.trans ?_ (congrArg (fun φ => φ ▷ O ≫ algebraTensor.evaluation _ p q) h).symm
  rw [comp_whiskerRight_assoc]
  rfl

/-- The families of left modules are sections over `LM`. -/
theorem uncurry_comp_proj {T : SSet.{u}} (f : T ⟶ (algebraModules p q : SSet.{u})) :
    uncurry (f ≫ (algebraModules p q).ι) ≫ algebraTensor.proj moduleOperad.proj p q = fst _ T := by
  have h : (f ≫ (algebraModules p q).ι) ≫ (ihom _).map (algebraTensor.proj moduleOperad.proj p q) =
      SSet.const (homVertexEquiv _ _ (𝟙 _)) :=
    (congrArg ((f ≫ Subcomplex.homOfLE inf_le_left) ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
  rw [← uncurry_natural_right, h, ← Monadicity.curry_fst_eq_const, uncurry_curry, Category.comp_id]

/-- The bifunctors of left modules lie over the smash product. -/
theorem bifunctor_map : algebraModules.bifunctor p q ≫ (ihom _).map q =
    SSet.const (homVertexEquiv _ _ (smashProj moduleOperad.proj p)) := by
  have hA := uncurry_comp_proj p q (𝟙 _)
  rw [Category.id_comp] at hA
  rw [algebraModules.bifunctor, ← curry_natural_right, ← Monadicity.curry_fst_eq_const,
    Category.assoc, Category.assoc, algebraTensor.evaluation_comp]
  have h : uncurry (algebraModules p q).ι ▷ O ≫
      smashProj (algebraTensor.proj moduleOperad.proj p q ≫ moduleOperad.proj) p =
        smashProj (fst _ (algebraModules p q : SSet.{u}) ≫ moduleOperad.proj) p := by
    rw [← hA]
    rfl
  refine congrArg curry ((congrArg (_ ≫ ·) h).trans ?_)
  rfl

variable {p q} in
/-- The value at the module colour is the algebra on which a left module acts. -/
theorem comp_module {Φ : (algebraModules p q : SSet.{u}) ⟶ (moduleBifunctors p q : SSet.{u})}
    (hΦ : Φ ≫ (moduleBifunctors p q).ι = algebraModules.bifunctor p q) :
    Φ ≫ moduleBifunctors.module p q = algebraModules.module p q := by
  rw [moduleBifunctors.module, reassoc_of% hΦ]
  rfl

variable [Quasicategory O] {q} (hq : IsCoCartesianFibration q)
include hq

omit [Quasicategory O] in
/-- A family of sections over `LM` consists of left modules if its values at inert edges are
coCartesian. -/
theorem range_curry_le {T : SSet.{u}}
    (f : (moduleOperad.{u} : SSet.{u}) ⊗ T ⟶ (algebraTensor moduleOperad.proj p q : SSet.{u}))
    (hf : f ≫ algebraTensor.proj moduleOperad.proj p q = fst _ T)
    (hi : ∀ (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) (t : T _⦋0⦌) (x : O _⦋0⦌),
      IsInertEdgeOver moduleOperad.proj e → IsCoCartesianEdge q
        ((algebraTensor.evaluation moduleOperad.proj p q).app _
          (f.app _ (e, T.σ 0 t), O.σ 0 x))) :
    Subcomplex.range (curry f) ≤ algebraModules p q := by
  have hf' : f ≫ algebraTensor.proj moduleOperad.proj p q ≫ moduleOperad.proj =
      fst _ T ≫ moduleOperad.proj :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ moduleOperad.proj) hf)
  refine le_inf (range_le_fibre _ _ _ ?_) (le_inf (range_le_fibre _ _ _ ?_)
    (range_le_fullSubcomplex _ fun t => ?_))
  · rw [← curry_natural_right, hf, ← Monadicity.curry_fst_eq_const, Category.comp_id]
  · rw [← curry_natural_right, hf', ← Monadicity.curry_fst_eq_const]
  change IsOperadMap _ _ _
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry]
  have hb : (lift (𝟙 _) (SSet.const t) ≫ f) ≫ algebraTensor.proj moduleOperad.proj p q = 𝟙 _ := by
    rw [Category.assoc, hf, lift_fst]
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, hf', lift_fst_assoc, Category.id_comp]
  have he' := congrArg (fun φ => φ.app _ e) hb
  refine (algebraTensor.isInertEdgeOver_iff moduleOperad.proj p hq
    ((congrArg (IsInertEdgeOver moduleOperad.proj) he').mpr he)).2
      ((algebraTensor.isCoCartesianEdge_iff moduleOperad.proj p hq _).2 fun x => ?_)
  refine (congrArg (fun z => IsCoCartesianEdge q ((algebraTensor.evaluation moduleOperad.proj
    p q).app _ (f.app _ (e, z), O.σ 0 x))) (algebraTensor.const_app_edge t e)).mpr (hi e t x he)

/-- A family of bifunctors of ∞-operads comes from a family of left modules in the algebras. -/
theorem existsUnique_comp_bifunctor {T : SSet.{u}} (g : T ⟶ (moduleBifunctors p q : SSet.{u})) :
    ∃! f : T ⟶ (algebraModules p q : SSet.{u}),
      f ≫ algebraModules.bifunctor p q = g ≫ (moduleBifunctors p q).ι := by
  let r : (moduleOperad.{u} : SSet.{u}) ⟶ NFin.{u} := moduleOperad.proj
  let G : ((moduleOperad.{u} : SSet.{u}) ⊗ O) ⊗ T ⟶ V := uncurry (g ≫ (moduleBifunctors p q).ι)
  have hGq : G ≫ q = fst _ _ ≫ smashProj r p := by
    have h : (g ≫ (moduleBifunctors p q).ι) ≫ (ihom _).map q =
        SSet.const (homVertexEquiv _ _ (smashProj r p)) :=
      (congrArg ((g ≫ Subcomplex.homOfLE inf_le_left) ≫ ·) (fibre_ι_comp _ _)).trans
        (comp_const _ _)
    rw [← uncurry_natural_right, h, ← Monadicity.curry_fst_eq_const, uncurry_curry]
  have hG : ∀ (t : T _⦋0⦌) (e : ((moduleOperad.{u} : SSet.{u}) ⊗ O) _⦋1⦌), G.app _ (e, T.σ 0 t) =
      ((homVertexEquiv _ V).symm (g.app _ t).1).app _ e := fun t e => by
    have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ (moduleBifunctors p q).ι) t
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ e) h).symm
    exact congrArg (fun z => G.app _ (e, z)) (algebraTensor.const_app_edge t e).symm
  have hg : ∀ (t : T _⦋0⦌) (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) (e' : O _⦋1⦌),
      IsInertEdgeOver r e → IsInertEdgeOver p e' →
        IsInertEdgeOver q (G.app _ ((e, e'), T.σ 0 t)) := fun t e e' he he' =>
    (congrArg (IsInertEdgeOver q) (hG t (e, e'))).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 (g.app _ t).2.2 e e' he he')
  obtain ⟨f', ⟨h₁, h₂⟩, h₃⟩ := algebraTensor.existsUnique_lift r p q (fst _ T)
    (lift (fst _ T ▷ O) (fst _ _ ≫ snd _ T) ≫ G) (by
      rw [Category.assoc, hGq]
      rfl) fun v e he => hg v.2 _ _ (isInertEdgeOver_σ_zero _ v.1) he
  have hr : Subcomplex.range (curry f') ≤ algebraModules p q :=
    range_curry_le p hq f' h₁ fun e t x he => (congrArg (IsCoCartesianEdge q)
      (congrArg (fun φ => φ.app _ ((e, T.σ 0 t), O.σ 0 x)) h₂)).mpr
        (hg t e _ he (isInertEdgeOver_σ_zero p x)).2
  have hι : Subcomplex.lift (curry f') hr ≫ (algebraModules p q).ι = curry f' := rfl
  refine ⟨Subcomplex.lift (curry f') hr, ?_, fun f₂ h => ?_⟩
  · refine (comp_bifunctor p q _).trans ?_
    rw [hι, uncurry_curry, h₂]
    exact curry_uncurry _
  · refine (cancel_mono (algebraModules p q).ι).1 (Eq.trans ?_ hι.symm)
    refine uncurry_injective ((h₃ _ ⟨?_, ?_⟩).trans (uncurry_curry _).symm)
    · exact uncurry_comp_proj p q f₂
    · have h' := (comp_bifunctor p q f₂).symm.trans h
      simp only [G]
      rw [← h', uncurry_curry]
      rfl

omit [Quasicategory O] in
/-- A left module in the algebras sends pairs of inert edges to inert edges. -/
theorem isInertEdgeOver_evaluation_pair (M : (algebraModules p q : SSet.{u}) _⦋0⦌)
    (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) (e' : O _⦋1⦌)
    (he : IsInertEdgeOver moduleOperad.proj e) (he' : IsInertEdgeOver p e') :
    IsInertEdgeOver q ((algebraTensor.evaluation moduleOperad.proj p q).app _
      (((homVertexEquiv _ _).symm M.1).app _ e, e')) := by
  let F : (moduleOperad.{u} : SSet.{u}) ⟶ (algebraTensor moduleOperad.proj p q : SSet.{u}) :=
    (homVertexEquiv _ _).symm M.1
  have hF : F ≫ algebraTensor.proj moduleOperad.proj p q = 𝟙 _ :=
    (homVertexEquiv_symm_map_app _ _).symm.trans ((Equiv.symm_apply_eq _).2
      ((vertex_mem_fibre_iff _ _ _).1 M.2.1))
  have hFe : (algebraTensor.proj moduleOperad.proj p q).app _ (F.app _ e) = e :=
    congrArg (fun φ => φ.app _ e) hF
  have hi := ((vertex_mem_fullSubcomplex_iff _).1 M.2.2.2).2 e he
  have hc := (algebraTensor.isInertEdgeOver_iff moduleOperad.proj p hq
    ((congrArg (IsInertEdgeOver _) hFe).mpr he)).1 hi
  refine ⟨?_, algebraTensor.isCoCartesianEdge_evaluation moduleOperad.proj p hq hc he'⟩
  refine (congrArg (fun φ => NFin.IsInertEdge (φ.app _ (F.app _ e, e')))
    (algebraTensor.evaluation_comp moduleOperad.proj p q)).mpr ?_
  exact isInertEdge_smashProj _ _ hi.1 he'.1

/-- **Left modules in the algebras** are the bifunctors of ∞-operads from `LM` and `O` to `V`. -/
theorem exists_isIso_bifunctor :
    ∃ Φ : (algebraModules p q : SSet.{u}) ⟶ (moduleBifunctors p q : SSet.{u}), IsIso Φ ∧
      Φ ≫ (moduleBifunctors p q).ι = algebraModules.bifunctor p q := by
  have hr : Subcomplex.range (algebraModules.bifunctor p q) ≤ moduleBifunctors p q := by
    refine le_inf (range_le_fibre _ _ _ (bifunctor_map p q))
      (range_le_fullSubcomplex _ fun M e e' he he' => ?_)
    refine (congrArg (fun φ => IsInertEdgeOver q (φ.app _ (e, e')))
      (homVertexEquiv_bifunctor p q M)).mpr ?_
    exact isInertEdgeOver_evaluation_pair p hq M e e' he he'
  let Φ : (algebraModules p q : SSet.{u}) ⟶ (moduleBifunctors p q : SSet.{u}) :=
    Subcomplex.lift _ hr
  have hΦ : Φ ≫ (moduleBifunctors p q).ι = algebraModules.bifunctor p q := rfl
  obtain ⟨s, hs, -⟩ := existsUnique_comp_bifunctor p hq (𝟙 (moduleBifunctors p q : SSet.{u}))
  have hs' : s ≫ Φ = 𝟙 _ := (cancel_mono (moduleBifunctors p q).ι).1 hs
  refine ⟨Φ, ⟨s, ?_, hs'⟩, hΦ⟩
  refine (existsUnique_comp_bifunctor p hq Φ).unique ?_ ?_
  · exact (congrArg (Φ ≫ ·) hs).trans rfl
  · exact (Category.id_comp _).trans hΦ.symm

/-- The bifunctors of ∞-operads are those that come from left modules. -/
theorem mem_moduleBifunctors_iff (x : ((ihom ((moduleOperad.{u} : SSet.{u}) ⊗ O)).obj V) _⦋0⦌) :
    x ∈ (moduleBifunctors p q).obj _ ↔
      ∃ M : (algebraModules p q : SSet.{u}) _⦋0⦌, (algebraModules.bifunctor p q).app _ M = x := by
  obtain ⟨Φ, hΦ, hι⟩ := exists_isIso_bifunctor p hq
  rw [← hι]
  refine ⟨fun hx => ⟨(inv Φ).app _ ⟨x, hx⟩, ?_⟩, ?_⟩
  · exact congrArg (fun f => (f.app (op ⦋0⦌) ⟨x, hx⟩).1) (IsIso.inv_hom_id Φ)
  · rintro ⟨M, rfl⟩
    exact (Φ.app _ M).2

end ChainFactorization

end
