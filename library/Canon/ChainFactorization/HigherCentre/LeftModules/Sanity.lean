import Canon.ChainFactorization.HigherCentre.LeftModules
import Canon.ChainFactorization.HigherCentre.Sanity
import Canon.ChainFactorization.ModuleEnvelope.Sanity
import Canon.Lemmas.ChainFactorization.HochschildBifunctors
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Published2.InfinityPreoperad.Algebras

/-!
# Tests for left modules in the algebras over an ∞-operad

The families with one point in each member are the ∞-operad `LM`.  The algebras over an ∞-operad
with their tensor product are those of its ∞-preoperad, and over a single point they are the
algebras.  Left modules in the algebras are the algebras over `LM` in the symmetric monoidal
∞-category of algebras, and the bifunctors of ∞-operads from `LM` and the given ∞-operad.  They act
on algebras, they form an ∞-category, and over the little cubes those that act on a given algebra
are the actions on it of `HigherCentre`.  In a join-semilattice an algebra is a left module over
itself and over the unit, which differ at the algebra colour only.  Over the commutative operad an
element of a join-semilattice acts on the elements above it and on no others.  A section over `LM`
of the algebras whose value at the algebra colour depends on the module colour beside it is no left
module.
-/

namespace ChainFactorization

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  InfinityCat FactorizationHomology Limits
open SSet hiding operadAlgebras

noncomputable section

/-! ### The ∞-operad `LM` -/

/-- An object of `LM`, with its points as members. -/
def toModuleOperad : nerve leftModuleOperad.Pair ⟶ (moduleOperad.{0} : SSet.{0}) :=
  Subcomplex.lift (nerveMap operadUnit) (range_le_fullSubcomplex _ fun _ => Function.bijective_id)

/-- The families with one point in each member are the ∞-operad `LM`, and the module colour is that
of `LM`. -/
theorem isEquivalence_toModuleOperad :
    toModuleOperad ≫ moduleOperad.proj = InfinityCat.leftModuleOperad ∧
      IsEquivalence toModuleOperad ∧
      toModuleOperad.app (op ⦋0⦌) (nerveEquiv.symm (leftModuleOperad.Pair.mk 1 Set.univ)) =
        moduleOperad.module := by
  let P : ObjectProperty ModuleFamily.{0} := fun X => Function.Bijective X.index
  let F : leftModuleOperad.Pair ⥤ P.FullSubcategory :=
    P.lift operadUnit fun _ => Function.bijective_id
  have : F.Faithful := ⟨fun h => congrArg (fun φ => φ.hom.1.1) h⟩
  have : F.Full := ⟨fun g => ⟨g.hom.1.1, ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext rfl
    (funext fun i => ((g.hom.2 i).trans (Option.map_id' ▸ rfl)).symm)))⟩⟩
  have : F.EssSurj := ⟨fun X => by
    let e := Equiv.ofBijective X.obj.index X.property
    let f : F.obj X.obj.points ⟶ X :=
      ObjectProperty.homMk ⟨(leftModuleOperad.Pair.Hom.id _, fun i => some (e i)), fun _ => rfl⟩
    let g : X ⟶ F.obj X.obj.points :=
      ObjectProperty.homMk ⟨(leftModuleOperad.Pair.Hom.id _, fun i => some (e.symm i)),
        fun i => congrArg some (e.symm_apply_apply i)⟩
    have h : 𝟙 X.obj.points ≫ 𝟙 X.obj.points = 𝟙 _ := Category.comp_id _
    exact ⟨_, ⟨⟨f, g, ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext h
      (funext fun i => congrArg some (e.symm_apply_apply i)))),
        ObjectProperty.hom_ext _ (Subtype.ext (Prod.ext h
      (funext fun i => congrArg some (e.apply_symm_apply i))))⟩⟩⟩⟩
  have : F.IsEquivalence := {}
  refine ⟨rfl, ?_, Subtype.ext (ComposableArrows.ext₀ ?_)⟩
  · exact (EquivalenceSanity.isEquivalence_nerveMap F.asEquivalence).iso_comp_iso (Iso.refl _)
      ⟨nerveToFull P, fullToNerve P, nerveToFull_fullToNerve P, fullToNerve_nerveToFull P⟩
  · exact congrArg (fun i : Fin 1 → Fin 1 => (⟨1, leftModuleOperad.Pair.mk 1 Set.univ, i⟩ :
      ModuleFamily.{0})) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- The algebra colour `𝔞` of `LM`. -/
def algebraColour : (moduleOperad.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm ModuleFamily.algebra, (vertex_mem_fullSubcomplex_iff _).2
    ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩⟩

/-- The projection of the pair of the two colours to the algebra colour. -/
def pairToAlgebra : (moduleOperad.{u} : SSet.{u}) _⦋1⦌ :=
  ⟨ComposableArrows.mk₁ ModuleFamily.toAlgebra,
    mem_fullSubcomplex_of_edge (nerve.edgeMk ModuleFamily.toAlgebra) Function.bijective_id
      ((vertex_mem_fullSubcomplex_iff _).1 algebraColour.2)⟩

/-! ### The tensor product of algebras -/

variable {O V : SSet.{u}} {p : O ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- The algebras over an ∞-operad with their tensor product are those of its ∞-preoperad. -/
theorem algebraTensor_eq_algebras (hp : IsInfinityOperad p) :
    algebraTensor (𝟙 NFin.{u}) p q =
      Published2.InfinityPreoperad.algebras (Published2.InfinityPreoperad.ofOperad hp) q :=
  rfl

/-- The smash product with `⟨1⟩` changes nothing. -/
theorem smashProj_one {K : SSet.{u}} (p : O ⟶ NFin.{u}) :
    smashProj (SSet.const (NFin.pt 1) : K ⟶ NFin.{u}) p = snd K O ≫ p := by
  ext Δ x
  let α : ComposableArrows FinPtd.{u} Δ.unop.len := p.app Δ x.2
  exact CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (one_mul (α.obj i).card))
    fun i j h => FinPtd.smash_map_one (α.map h)

/-- The objects of `Alg_O(V)^⊗ ⟶ K` over an object of `K` with one point are the algebras over `O` in
`V`. -/
theorem isOperadMap_iff_exists_algebraTensor {K : SSet.{u}} {k : K ⟶ NFin.{u}} {a : K _⦋0⦌}
    (ha : k.app _ a = NFin.pt 1) (F : O ⟶ V) :
    IsOperadMap p q F ↔ ∃ v : (algebraTensor k p q : SSet.{u}) _⦋0⦌,
      (algebraTensor.proj k p q).app _ v = a ∧
        lift (SSet.const v) (𝟙 O) ≫ algebraTensor.evaluation k p q = F := by
  have hk (T : SSet.{u}) : smashProj ((SSet.const a : T ⟶ K) ≫ k) p = snd T O ≫ p := by
    rw [const_comp, ha, smashProj_one]
  constructor
  · rintro ⟨hF, hF'⟩
    obtain ⟨f, ⟨hf₁, hf₂⟩, -⟩ := algebraTensor.existsUnique_lift k p q
      (SSet.const a : Δ[0] ⟶ K) (snd Δ[0] O ≫ F)
      ((Category.assoc _ _ _).trans ((congrArg (snd Δ[0] O ≫ ·) hF).trans (hk _).symm))
      fun v e he => hF' e he
    obtain ⟨v, rfl⟩ : ∃ v, f = SSet.const v :=
      ⟨yonedaEquiv f, yonedaEquiv.injective (yonedaEquiv_const _).symm⟩
    refine ⟨v, ?_, ?_⟩
    · rw [const_comp] at hf₁
      exact (yonedaEquiv_const _).symm.trans ((congrArg _ hf₁).trans (yonedaEquiv_const _))
    · have h : lift (SSet.const v) (𝟙 O) =
          lift (stdSimplex.isTerminalObj₀.from O) (𝟙 O) ≫ SSet.const v ▷ O := by
        rw [lift_whiskerRight, comp_const]
      rw [h, Category.assoc, hf₂, lift_snd_assoc, Category.id_comp]
  · rintro ⟨v, rfl, rfl⟩
    refine ⟨?_, fun e he => ?_⟩
    · have h : lift (SSet.const v) (𝟙 O) = lift (𝟙 O) (𝟙 O) ≫ SSet.const v ▷ O := by
        rw [lift_whiskerRight, comp_const]
      have h' : (SSet.const v : O ⟶ _) ▷ O ≫ smashProj (algebraTensor.proj k p q ≫ k) p =
          smashProj ((SSet.const ((algebraTensor.proj k p q).app _ v) : O ⟶ K) ≫ k) p := by
        rw [← const_comp]
        rfl
      rw [Category.assoc, algebraTensor.evaluation_comp, h, Category.assoc, h', hk,
        lift_snd_assoc, Category.id_comp]
    · have h := algebraTensor.isInertEdgeOver_evaluation k p q v e he
      rw [← algebraTensor.const_app_edge v e] at h
      exact h

/-! ### Left modules as bifunctors of ∞-operads -/

/-- A left module in the algebras as a functor of two variables, in `LM` and in `O`. -/
abbrev valueMap (M : (algebraModules p q : SSet.{u}) _⦋0⦌) :
    (moduleOperad.{u} : SSet.{u}) ⊗ O ⟶ V :=
  (homVertexEquiv _ V).symm ((algebraModules.bifunctor p q).app _ M)

/-- The functor of two variables of a left module lies over the smash product. -/
theorem valueMap_comp (M : (algebraModules p q : SSet.{u}) _⦋0⦌) :
    valueMap M ≫ q = smashProj moduleOperad.proj p :=
  (homVertexEquiv_symm_map_app q _).symm.trans ((Equiv.symm_apply_eq _).2
    (congrArg (fun f => f.app (op ⦋0⦌) M) (bifunctor_map p q)))

/-- It sends each pair of inert edges to an inert edge. -/
theorem isInertEdgeOver_valueMap (hq : IsCoCartesianFibration q)
    (M : (algebraModules p q : SSet.{u}) _⦋0⦌) {e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌}
    {e' : O _⦋1⦌} (he : IsInertEdgeOver moduleOperad.proj e) (he' : IsInertEdgeOver p e') :
    IsInertEdgeOver q ((valueMap M).app _ (e, e')) :=
  (congrArg (fun φ => IsInertEdgeOver q (φ.app _ (e, e'))) (homVertexEquiv_bifunctor p q M)).mpr
    (isInertEdgeOver_evaluation_pair p hq M e e' he he')

/-- **Left modules in the algebras** are the bifunctors of ∞-operads from `LM` and `O`: every
functor of two variables with these two properties comes from exactly one left module. -/
theorem existsUnique_valueMap_eq [Quasicategory O] (hq : IsCoCartesianFibration q)
    (G : (moduleOperad.{u} : SSet.{u}) ⊗ O ⟶ V) (hG : G ≫ q = smashProj moduleOperad.proj p)
    (hi : ∀ (e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌) (e' : O _⦋1⦌),
      IsInertEdgeOver moduleOperad.proj e → IsInertEdgeOver p e' →
        IsInertEdgeOver q (G.app _ (e, e'))) :
    ∃! M : (algebraModules p q : SSet.{u}) _⦋0⦌, valueMap M = G := by
  have hM : homVertexEquiv _ _ G ∈ (moduleBifunctors p q).obj _ := by
    refine ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) hG),
      (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  obtain ⟨M, hM⟩ := (mem_moduleBifunctors_iff p hq _).1 hM
  refine ⟨M, (Equiv.symm_apply_eq _).2 hM, fun M' h => ?_⟩
  obtain ⟨Φ, hΦ, hι⟩ := exists_isIso_bifunctor p hq
  refine (mono_iff_injective (Φ.app (op ⦋0⦌))).1 inferInstance (Subtype.ext ?_)
  have h' := ((Equiv.symm_apply_eq _).1 h).trans hM.symm
  rwa [← hι] at h'

/-- Left modules in the algebras and their morphisms are bifunctors of ∞-operads and their natural
transformations. -/
theorem exists_isIso_moduleBifunctors [Quasicategory O] (hq : IsCoCartesianFibration q) :
    ∃ Φ : (algebraModules p q : SSet.{u}) ⟶ (moduleBifunctors p q : SSet.{u}), IsIso Φ ∧
      Φ ≫ (moduleBifunctors p q).ι = algebraModules.bifunctor p q :=
  exists_isIso_bifunctor p hq

/-- The algebra on which a left module acts is its value at the module colour. -/
theorem module_app (M : (algebraModules p q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv O V).symm ((algebraModules.module p q).app _ M) =
      lift (SSet.const moduleOperad.module) (𝟙 O) ≫ valueMap M :=
  homVertexEquiv_symm_pre_app (lift (SSet.const moduleOperad.module) (𝟙 O))
    ((algebraModules.bifunctor p q).app _ M)

/-- The algebra on which a left module acts is an algebra over the operad. -/
theorem range_module_le : Subcomplex.range (algebraModules.module p q) ≤ operadAlgebras p q := by
  have h : lift (SSet.const moduleOperad.module) (𝟙 O) ≫ smashProj moduleOperad.proj.{u} p = p := by
    refine Eq.trans ?_ (moduleInclusion_comp_smashProj p)
    ext Δ x
    rfl
  have hm : algebraModules.module p q ≫ (ihom O).map q = SSet.const (homVertexEquiv _ _ p) := by
    refine (Category.assoc _ _ _).trans ((congrArg (algebraModules.bifunctor p q ≫ ·)
      ((MonoidalClosed.pre _).naturality q).symm).trans ?_)
    rw [reassoc_of% bifunctor_map p q, const_comp]
    exact congrArg (fun f => SSet.const (homVertexEquiv O NFin.{u} f)) h
  refine le_inf (range_le_fibre _ _ _ hm) (range_le_fullSubcomplex _ fun M => ⟨?_, fun e he => ?_⟩)
  · exact (homVertexEquiv_symm_map_app q _).symm.trans ((Equiv.symm_apply_eq _).2
      (congrArg (fun f => f.app (op ⦋0⦌) M) hm))
  · let F : (moduleOperad.{u} : SSet.{u}) ⟶ (algebraTensor moduleOperad.proj p q : SSet.{u}) :=
      (homVertexEquiv _ _).symm M.1
    have hM := (module_app M).trans (congrArg (_ ≫ ·) (homVertexEquiv_bifunctor p q M))
    refine (congrArg (fun φ => IsInertEdgeOver q (φ.app _ e)) hM).mpr ?_
    have h := algebraTensor.isInertEdgeOver_evaluation moduleOperad.proj p q
      (F.app _ moduleOperad.module) e he
    refine (congrArg (fun z => IsInertEdgeOver q
      ((algebraTensor.evaluation moduleOperad.proj p q).app _ (z, e))) ?_).mpr h
    exact (congrArg (F.app _) (algebraTensor.const_app_edge _ e)).trans (σ_naturality_apply F 0 _)

/-- A section of `t` lies over whatever lies under `t`. -/
theorem fibre_id_le {L X S : SSet.{u}} (t : X ⟶ L) (r : L ⟶ S) :
    fibre ((ihom L).map t) (homVertexEquiv L L (𝟙 L)) ≤
      fibre ((ihom L).map (t ≫ r)) (homVertexEquiv L S r) := by
  refine (Subfunctor.range_ι _).symm.trans_le (range_le_fibre _ _ _ ?_)
  rw [Functor.map_comp]
  refine (congrArg (· ≫ (ihom L).map r) (fibre_ι_comp ((ihom L).map t) _)).trans
    ((const_comp _ _).trans ?_)
  exact congrArg (fun f => SSet.const (homVertexEquiv L S f)) (Category.id_comp r)

/-- The left modules in the algebras form an ∞-category. -/
theorem quasicategory_algebraModules [InnerFibration q] :
    Quasicategory (algebraModules p q : SSet.{u}) := by
  let L : SSet.{u} := moduleOperad
  let r : L ⟶ NFin.{u} := moduleOperad.proj
  let t := algebraTensor.proj r p q
  have hq : InnerFibration (pullback.snd ((ihom O).map q) (smashFamily r p)) :=
    ⟨MorphismProperty.pullback_snd _ _ (inferInstance : InnerFibration ((ihom O).map q)).mem⟩
  have : InnerFibration t :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem hq.mem⟩
  have h := quasicategory_fibre ((ihom L).map t) (homVertexEquiv L L (𝟙 L))
  have e : algebraModules p q = fibre ((ihom L).map t) (homVertexEquiv L L (𝟙 L)) ⊓
      InfinityCat.fullSubcomplex _ {F | IsOperadMap r (t ≫ r) ((homVertexEquiv L _).symm F)} :=
    (inf_assoc _ _ _).symm.trans (congrArg (· ⊓ _) (inf_eq_left.2 (fibre_id_le t r)))
  rw [e]
  exact quasicategory_inf_fullSubcomplex _ _

/-- Left modules in the algebras are the algebras over `LM` in the symmetric monoidal ∞-category of
algebras. -/
theorem isOperadMap_iff_exists_valueMap_eq [Quasicategory O] (hq : IsCoCartesianFibration q)
    {F : (moduleOperad.{u} : SSet.{u}) ⟶ (algebraTensor (𝟙 NFin.{u}) p q : SSet.{u})}
    (hF : F ≫ algebraTensor.proj _ p q = moduleOperad.proj) :
    IsOperadMap moduleOperad.proj (algebraTensor.proj (𝟙 NFin.{u}) p q) F ↔
      ∃ M : (algebraModules p q : SSet.{u}) _⦋0⦌,
        valueMap M = F ▷ O ≫ algebraTensor.evaluation (𝟙 NFin.{u}) p q := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hG : (F ▷ O ≫ algebraTensor.evaluation (𝟙 NFin.{u}) p q) ≫ q =
      smashProj moduleOperad.proj p := by
    rw [Category.assoc, algebraTensor.evaluation_comp, ← hF]
    rfl
  refine ⟨fun h => ?_, fun ⟨M, hM⟩ => ⟨hF, fun e he => ?_⟩⟩
  · refine (existsUnique_valueMap_eq hq _ hG fun e e' he he' => ⟨?_, ?_⟩).exists
    · exact (congrArg (fun φ => NFin.IsInertEdge (φ.app _ (e, e'))) hG).mpr
        (isInertEdge_smashProj _ _ he.1 he'.1)
    · exact algebraTensor.isCoCartesianEdge_evaluation _ p hq (h.2 e he).2 he'
  · refine ⟨(congrArg (fun φ => NFin.IsInertEdge (φ.app _ e)) hF).mpr he.1,
      (algebraTensor.isCoCartesianEdge_iff _ p hq _).2 fun x => ?_⟩
    exact (congrArg (fun φ => IsCoCartesianEdge q (φ.app _ (e, O.σ 0 x))) hM).mp
      (isInertEdgeOver_valueMap hq M he (isInertEdgeOver_σ_zero p x)).2

/-- Functors on envelopes that are symmetric monoidal in each variable restrict to left modules. -/
theorem existsUnique_valueMap_eq_of_mem_funBitensor [Quasicategory O]
    (hq : IsCoCartesianFibration q) {F : nerve ModuleFamily.{u} ⊗ O ⟶ V}
    (hF : homVertexEquiv _ V F ∈ (FunBitensor moduleEnvelope p q).obj _) :
    ∃! M : (algebraModules p q : SSet.{u}) _⦋0⦌, valueMap M = moduleOperad.ι ▷ O ≫ F := by
  have h : F ≫ q = smashProj moduleEnvelope p :=
    (homVertexEquiv _ _).injective ((vertex_mem_fibre_iff _ _ _).1 hF.1)
  refine existsUnique_valueMap_eq hq _ ?_ fun e e' he he' => ?_
  · rw [Category.assoc, h]
    rfl
  · have he₁ := (FieldTheoryResults.DefectTriple.isInertEdgeOver_moduleOperad_iff e).1 he
    exact isInertEdgeOver_of_mem_funBitensor _ _ q F hF _ _ ⟨he.1, he₁⟩ he'

/-- The left modules in the algebras over single cubes that act on the algebra given by `B`. -/
abbrev modulesOn {d : ℕ} (q : V ⟶ NFin.{u})
    (B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌) :=
  fibre (algebraModules.module ((singleCubes.{u} d).ι ≫ cubeFamilies.proj d) q)
    (((MonoidalClosed.pre (singleCubes.{u} d).ι).app V).app _ B.1)

/-- Over the little cubes the actions on an algebra `B`, as functors on envelopes, are the left
modules in the algebras that act on `B`: restriction to the two ∞-operads is an equivalence. -/
theorem exists_isEquivalence_algebraActions {d : ℕ} (hq : IsCoCartesianFibration q)
    (B : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌) :
    ∃ i : (algebraActions (cubeFamilies.proj.{u} d) q B : SSet.{u}) ⟶ (modulesOn q B : SSet.{u}),
      i ≫ (modulesOn q B).ι ≫ algebraModules.bifunctor _ q =
          (algebraActions (cubeFamilies.proj.{u} d) q B).ι ≫
            (MonoidalClosed.pre (moduleOperad.ι ⊗ₘ (singleCubes.{u} d).ι)).app V ∧
        IsEquivalence i := by
  have := quasicategory_cubeFamilies.{u} d
  have : Quasicategory (singleCubes.{u} d : SSet.{u}) := quasicategory_fullSubcomplex _
  obtain ⟨i, hi, hie⟩ := FieldTheoryResults.DefectTriple.exists_cubeModules_isEquivalence hq B
  have := hie.2.1
  obtain ⟨Φ, hΦ, hι⟩ := exists_isIso_bifunctor ((singleCubes.{u} d).ι ≫ cubeFamilies.proj d) hq
  obtain ⟨ψ, hψ, hψi⟩ := exists_isIso_fibre_comp Φ (comp_module hι)
    (((MonoidalClosed.pre (singleCubes.{u} d).ι).app V).app _ B.1)
  refine ⟨i ≫ ψ, ?_, hie.comp (isEquivalence_of_isIso ψ)⟩
  rw [← hι, Category.assoc, reassoc_of% hψ, hi]

/-! ### Examples -/

/-- The element with number `a`, by default the first, of the family at a vertex. -/
def elementAt {L : Type u} [SemilatticeSup L] [OrderBot L] {A : SSet.{u}}
    (F : A ⟶ nerve (JoinFam L)) (x : A _⦋0⦌) (a : ℕ := 0) : L :=
  JoinFam.memOr (JoinFam.vertexFam (F.app _ x)) ⊥ a

/-- In a join-semilattice an algebra `B` is a left module over itself and over the unit.  Both are
`B` at the module colour; at the algebra colour one is `B` and the other the unit. -/
theorem exists_modules_over_self_and_unit [Quasicategory O] {L : Type u} [SemilatticeSup L]
    [OrderBot L]
    (B : (FunTensor p (JoinFam.proj L) : SSet.{u}) _⦋0⦌) (s : O _⦋0⦌)
    (a : Fin (baseSet p s).card) :
    ∃ M M' : (algebraModules p (JoinFam.proj L) : SSet.{u}) _⦋0⦌,
      (algebraModules.module _ _).app _ M = B.1 ∧ (algebraModules.module _ _).app _ M' = B.1 ∧
      elementAt (valueMap M) (algebraColour, s) a = algebraValue B s a ∧
      elementAt (valueMap M') (algebraColour, s) a = ⊥ := by
  have key : ∀ v : (algebraActions p (JoinFam.proj L) B : SSet.{u}) _⦋0⦌,
      ∃ M : (algebraModules p (JoinFam.proj L) : SSet.{u}) _⦋0⦌,
        (algebraModules.module _ _).app _ M = B.1 ∧
        elementAt (valueMap M) (algebraColour, s) a =
          actionValue v s ModuleFamily.algebra (0 : Fin 1) a := fun v => by
    obtain ⟨M, hM, -⟩ := existsUnique_valueMap_eq_of_mem_funBitensor (p := p) (F := actionMap v)
      JoinFam.isCoCartesianFibration_proj (by rw [Equiv.apply_symm_apply]; exact v.2.1)
    refine ⟨M, (homVertexEquiv O _).symm.injective ?_, ?_⟩
    · rw [module_app, hM]
      exact moduleInclusion_comp_actionMap v
    · rw [hM]
      unfold actionValue
      refine congrArg₂ (fun (z : (nerve ModuleFamily.{u} ⊗ O) _⦋0⦌) (n : ℕ) =>
        JoinFam.memOr (JoinFam.vertexFam ((actionMap v).app _ z)) ⊥ n) ?_ ?_
      · exact Prod.ext (ComposableArrows.ext₀ rfl) rfl
      · simp [finProdFinEquiv]
  obtain ⟨M, h, h₁⟩ := key (selfAction B)
  obtain ⟨M', h', h₂⟩ := key (unitAction B)
  refine ⟨M, M', h, h', h₁.trans ?_, h₂.trans ?_⟩
  · exact (actionValue_weightedAction s isSelection_univ _ _ a).trans
      (if_pos ⟨(0 : Fin 1), Set.mem_univ _, rfl⟩)
  · exact (actionValue_weightedAction s isSelection_marked _ _ a).trans
      (if_neg fun ⟨_, hi, _⟩ => hi)

/-! ### Commutative algebras in a join-semilattice -/

/-- The pointed set `⟨1⟩`. -/
abbrev onePointed : NFin.{u} _⦋0⦌ :=
  (ComposableArrows.mk₀ (FinPtd.of 1) : ComposableArrows FinPtd.{u} 0)

/-- The action, from the pair of the two colours to the module colour. -/
def pairToModule : (moduleOperad.{u} : SSet.{u}) _⦋1⦌ :=
  ⟨ComposableArrows.mk₁ (ModuleFamily.regroup ModuleFamily.actingPair (fun _ => (0 : Fin 1)) ≫
      ModuleFamily.act),
    mem_fullSubcomplex_of_edge (nerve.edgeMk _) Function.bijective_id
      ((vertex_mem_fullSubcomplex_iff _).1 moduleOperad.module.2)⟩

variable {L : Type u}

section Preorder

variable [Preorder L] (v : ∀ X : ModuleFamily.{u}, Fin X.card → L)
  (hv : ∀ {X Y : ModuleFamily.{u}} (f : X ⟶ Y) i j, f.1.2 i = some j → v X i ≤ v Y j)

/-- The pointed set of the pairs of a member of a family and a point of a pointed set. -/
abbrev memberPairs : ModuleFamily.{u} × FinPtd.{u} ⥤ FinPtd.{u} :=
  ModuleFamily.indexFunctor.prod (𝟭 _) ⋙ FinPtd.smash

/-- The elements `v X i` of the members `i` of a family `X`, each once for every point of a pointed
set. -/
def memberTensor : ModuleFamily.{u} × FinPtd.{u} ⥤ JoinFam L where
  obj y := ⟨(memberPairs.obj y).card, fun z => v y.1 (finProdFinEquiv.symm z).1⟩
  map {y y'} f := ⟨memberPairs.map f, fun z z' hz => by
    obtain ⟨i, hi, hb⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact (hv f.1 _ i hi).trans_eq (congrArg (fun w => v y'.1 w.1)
      (Equiv.symm_apply_apply finProdFinEquiv (i, b)).symm)⟩
  map_id y := Subtype.ext (memberPairs.map_id y)
  map_comp f g := Subtype.ext (memberPairs.map_comp f g)

/-- These elements as a functor of two variables, in `LM` and in the commutative operad. -/
def memberMap : (moduleOperad.{u} : SSet.{u}) ⊗ NFin.{u} ⟶ nerve (JoinFam L) where
  app _ := ↾fun y => Functor.prod' y.1.1 y.2 ⋙ memberTensor v hv
  naturality _ _ _ := rfl

theorem memberMap_comp_proj :
    memberMap v hv ≫ JoinFam.proj L = smashProj moduleOperad.proj (𝟙 NFin.{u}) :=
  rfl

end Preorder

variable [SemilatticeSup L] [OrderBot L] (v : ∀ X : ModuleFamily.{u}, Fin X.card → L)
  (hv : ∀ {X Y : ModuleFamily.{u}} (f : X ⟶ Y) i j, f.1.2 i = some j → v X i ≤ v Y j)

/-- A pair of inert edges goes to an inert edge if the elements do not increase in the first. -/
theorem isInertEdgeOver_memberMap {e : (moduleOperad.{u} : SSet.{u}) _⦋1⦌} {e' : NFin.{u} _⦋1⦌}
    {X Y : ModuleFamily.{u}} {f : X ⟶ Y} (hf : e.1 = ComposableArrows.mk₁ f)
    (h : FinPtd.IsInert (ModuleFamily.indexFunctor.map f)) (he' : NFin.IsInertEdge e')
    (hle : ∀ j, ∃ i, f.1.2 i = some j ∧ v Y j ≤ v X i) :
    IsInertEdgeOver (JoinFam.proj L) ((memberMap v hv).app _ (e, e')) := by
  obtain ⟨N, N', g, rfl⟩ := ComposableArrows.mk₁_surjective e'
  have hval : (memberMap v hv).app (op ⦋1⦌) (e, (ComposableArrows.mk₁ g : NFin.{u} _⦋1⦌)) =
      ComposableArrows.mk₁ ((memberTensor v hv).map ((f, g) : (X, N) ⟶ (Y, N'))) := by
    refine (congrArg (fun z : ComposableArrows ModuleFamily.{u} 1 => (Functor.prod' z
      (ComposableArrows.mk₁ g) ⋙ memberTensor v hv : ComposableArrows (JoinFam L) 1)) hf).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [hval]
  refine ⟨isInert_smash (a := (_, _)) (b := (_, _)) (ModuleFamily.indexFunctor.map f, g) h he',
    JoinFam.isCoCartesianEdge_of_le_sup _ fun z => ?_⟩
  obtain ⟨i, hi, hvi⟩ := hle (finProdFinEquiv.symm z).1
  obtain ⟨b, hb, -⟩ := (show FinPtd.IsInert g from he') (finProdFinEquiv.symm z).2
  have e := Equiv.symm_apply_apply finProdFinEquiv (i, b)
  exact (hvi.trans_eq (congrArg (fun w => v X w.1) e).symm).trans
    (JoinFam.le_push ((memberTensor v hv).map ((f, g) : (X, N) ⟶ (Y, N'))).1
      ((memberTensor v hv).obj (X, N)).mem (a := finProdFinEquiv (i, b)) (b := z)
      (Option.bind_eq_some_iff.2 ⟨(finProdFinEquiv.symm z).1,
        (congrArg (fun w : Fin X.card × Fin N.card => f.1.2 w.1) e).trans hi,
        Option.map_eq_some_iff.2 ⟨_,
          (congrArg (fun w : Fin X.card × Fin N.card => g w.2) e).trans hb,
          Equiv.apply_symm_apply _ z⟩⟩))

theorem elementAt_memberMap :
    elementAt (memberMap v hv) (algebraColour, onePointed) = v ModuleFamily.algebra (0 : Fin 1) ∧
      elementAt (memberMap v hv) (moduleOperad.module, onePointed) =
        v ModuleFamily.module (0 : Fin 1) :=
  ⟨congrArg (v ModuleFamily.algebra) (Subsingleton.elim (α := Fin 1) _ _),
    congrArg (v ModuleFamily.module) (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- In a left module in commutative algebras the element at the algebra colour is at most that at
the module colour. -/
theorem elementAt_le (M : (algebraModules (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    elementAt (valueMap M) (algebraColour, onePointed) ≤
      elementAt (valueMap M) (moduleOperad.module, onePointed) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hG := valueMap_comp M
  have h₁ := (JoinFam.memOr_edge _ hG (pairToAlgebra, NFin.{u}.σ 0 onePointed)
    (FinPtd.smash.{u}.map ((ModuleFamily.indexFunctor.map ModuleFamily.toAlgebra.{u},
      𝟙 (FinPtd.of 1)) : (FinPtd.of.{u} 2, FinPtd.of 1) ⟶ (FinPtd.of.{u} 1, FinPtd.of 1)))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)).2
      (isInertEdgeOver_valueMap JoinFam.isCoCartesianFibration_proj M
        ((FieldTheoryResults.DefectTriple.isInertEdgeOver_moduleOperad_iff _).2
          ModuleFamily.isCoCartesianEdge_toAlgebra) (isInertEdgeOver_σ_zero _ _)).2 (0 : Fin 1)
  have h₂ := (JoinFam.memOr_edge _ hG (pairToModule, NFin.{u}.σ 0 onePointed)
    (FinPtd.smash.{u}.map ((ModuleFamily.indexFunctor.map (ModuleFamily.regroup
      ModuleFamily.actingPair.{u} (fun _ : Fin 2 => (0 : Fin 1)) ≫ ModuleFamily.act),
      𝟙 (FinPtd.of 1)) : (FinPtd.of.{u} 2, FinPtd.of 1) ⟶ (FinPtd.of.{u} 1, FinPtd.of 1)))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)).1
      (0 : Fin 2) (0 : Fin 1) rfl
  have ht : ((moduleOperad.{u} : SSet.{u}) ⊗ NFin.{u}).δ 0
      (pairToAlgebra, NFin.{u}.σ 0 onePointed) = (algebraColour, onePointed) :=
    Prod.ext (Subtype.ext (ComposableArrows.ext₀ rfl)) (ComposableArrows.ext₀ rfl)
  have ht' : ((moduleOperad.{u} : SSet.{u}) ⊗ NFin.{u}).δ 0
      (pairToModule, NFin.{u}.σ 0 onePointed) = (moduleOperad.module, onePointed) :=
    Prod.ext (Subtype.ext (ComposableArrows.ext₀ rfl)) (ComposableArrows.ext₀ rfl)
  have hs : ((moduleOperad.{u} : SSet.{u}) ⊗ NFin.{u}).δ 1 (pairToModule, NFin.{u}.σ 0 onePointed) =
      ((moduleOperad.{u} : SSet.{u}) ⊗ NFin.{u}).δ 1 (pairToAlgebra, NFin.{u}.σ 0 onePointed) :=
    Prod.ext (Subtype.ext (ComposableArrows.ext₀ rfl)) rfl
  rw [ht] at h₁
  rw [ht', hs] at h₂
  exact (h₁ _ (Fin.forall_fin_two.2 ⟨fun _ => le_rfl,
    fun hx => (Option.some_ne_none _ hx.symm).elim⟩)).trans h₂

open Classical in
/-- In a join-semilattice a commutative algebra is an element, and the algebra `a` acts on the
algebra `m` exactly if `a ≤ m`. -/
theorem exists_commutative_module_iff (a m : L) :
    (∃ M : (algebraModules (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌,
      elementAt (valueMap M) (algebraColour, onePointed) = a ∧
      elementAt ((homVertexEquiv _ _).symm ((algebraModules.module _ _).app _ M)) onePointed = m) ↔
        a ≤ m := by
  have hm : ∀ M : (algebraModules (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌,
      elementAt ((homVertexEquiv _ _).symm ((algebraModules.module _ _).app _ M)) onePointed =
        elementAt (valueMap M) (moduleOperad.module, onePointed) := fun M => by
    have h : (SSet.const moduleOperad.module : NFin.{u} ⟶ (moduleOperad.{u} : SSet.{u})).app _
        onePointed = moduleOperad.module :=
      (congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => (moduleOperad.{u} : SSet.{u}).map r.op moduleOperad.module)
        (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply _ _ _)
    refine (congrArg (elementAt · onePointed) (module_app M)).trans ?_
    exact congrArg (fun z => elementAt (valueMap M) (z, onePointed)) h
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨M, rfl, rfl⟩
    exact (elementAt_le M).trans_eq (hm M).symm
  let v : ∀ X : ModuleFamily.{u}, Fin X.card → L := fun X i =>
    if ∃ s ∈ X.points.2, X.index s = i then m else a
  have hv : ∀ {X Y : ModuleFamily.{u}} (f : X ⟶ Y) i j, f.1.2 i = some j → v X i ≤ v Y j := by
    intro X Y f i j hij
    simp only [v]
    split_ifs with h₁ h₂
    · exact le_rfl
    · obtain ⟨s, hs, rfl⟩ := h₁
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 ((f.2 s).symm.trans hij)
      exact absurd ⟨t, f.1.1.mem_of_map_eq hs ht, e⟩ h₂
    · exact h
    · exact le_rfl
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨M, hM, -⟩ := existsUnique_valueMap_eq JoinFam.isCoCartesianFibration_proj
      (memberMap v hv) (memberMap_comp_proj v hv) fun e e' he he' => by
    obtain ⟨X, Y, f, hf, -⟩ := FieldTheoryResults.DefectTriple.exists_eq_mk₁ e
    have hi : FinPtd.IsInert (ModuleFamily.indexFunctor.map f) :=
      (congrArg (fun z : ComposableArrows ModuleFamily.{u} 1 =>
        FinPtd.IsInert (ModuleFamily.indexFunctor.map z.hom)) hf).mp he.1
    refine isInertEdgeOver_memberMap v hv hf hi he'.1 fun j => ?_
    simp only [v]
    split_ifs with hj
    · obtain ⟨t, ht, rfl⟩ := hj
      obtain ⟨i, hi, hs⟩ := ModuleFamily.exists_marked f ht
      exact ⟨i, hi, le_of_eq (if_pos hs).symm⟩
    · obtain ⟨i, hi, -⟩ := hi j
      refine ⟨i, hi, ?_⟩
      split_ifs
      exacts [h, le_rfl]
  refine ⟨M, ?_, (hm _).trans ?_⟩
  · rw [hM]
    exact (elementAt_memberMap v hv).1.trans (if_neg fun ⟨_, hs, _⟩ => hs)
  · rw [hM]
    exact (elementAt_memberMap v hv).2.trans (if_pos ⟨(0 : Fin 1), Set.mem_univ _,
      Subsingleton.elim (α := Fin 1) _ _⟩)

open Classical in
/-- A section over `LM` of the algebras need not be a left module: its value at the algebra colour
may depend on the module colour beside it. -/
theorem exists_notMem_algebraModules :
    ∃ F : (moduleOperad.{u} : SSet.{u}) ⟶ (algebraTensor moduleOperad.proj (𝟙 NFin.{u})
        (JoinFam.proj (ULift.{u} Bool)) : SSet.{u}),
      F ≫ algebraTensor.proj _ _ _ = 𝟙 _ ∧
        homVertexEquiv _ _ F ∉ (algebraModules (𝟙 NFin.{u}) (JoinFam.proj _)).obj _ := by
  let v : ∀ X : ModuleFamily.{u}, Fin X.card → ULift.{u} Bool := fun X _ =>
    if X.points.2 = ∅ then ⊤ else ⊥
  have hv : ∀ {X Y : ModuleFamily.{u}} (f : X ⟶ Y) i j, f.1.2 i = some j → v X i ≤ v Y j := by
    intro X Y f i j _
    simp only [v]
    split_ifs with h₁ h₂
    · exact le_rfl
    · obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.2 h₂
      obtain ⟨-, -, s, hs, -⟩ := ModuleFamily.exists_marked f ht
      exact absurd (h₁ ▸ hs) (Set.notMem_empty s)
    · exact bot_le
    · exact le_rfl
  obtain ⟨F, ⟨hF, hv'⟩, -⟩ := algebraTensor.existsUnique_lift moduleOperad.proj (𝟙 NFin.{u})
      (JoinFam.proj _) (𝟙 _) (memberMap v hv) (memberMap_comp_proj v hv) fun x e he => by
    obtain ⟨X, hX⟩ := ComposableArrows.mk₀_surjective x.1
    exact isInertEdgeOver_memberMap v hv (f := 𝟙 X)
      ((congrArg ((nerve ModuleFamily.{u}).σ 0) hX).trans (nerve.σ₀_mk₀_eq X))
      ((congrArg FinPtd.IsInert (ModuleFamily.indexFunctor.map_id X)).mpr (FinPtd.isInert_id _))
      he.1 fun j => ⟨j, rfl, le_rfl⟩
  refine ⟨F, hF, fun hM => ?_⟩
  have h := elementAt_le ⟨_, hM⟩
  have e : valueMap ⟨_, hM⟩ = memberMap v hv := (homVertexEquiv_bifunctor _ _ _).trans (by
    rw [Equiv.symm_apply_apply, hv'])
  rw [e, (elementAt_memberMap v hv).1, (elementAt_memberMap v hv).2] at h
  have h₁ : v ModuleFamily.algebra (0 : Fin 1) = ⊤ := if_pos rfl
  have h₂ : v ModuleFamily.module (0 : Fin 1) = ⊥ :=
    if_neg (Set.nonempty_iff_ne_empty.1 ⟨(0 : Fin 1), Set.mem_univ _⟩)
  rw [h₁, h₂] at h
  exact Bool.false_ne_true (congrArg ULift.down (le_bot_iff.1 h)).symm

end

end ChainFactorization
