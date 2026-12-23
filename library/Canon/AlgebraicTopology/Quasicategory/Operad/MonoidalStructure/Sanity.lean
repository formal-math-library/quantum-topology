import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity
import Canon.AlgebraicTopology.Quasicategory.CommMon.Sanity
import Canon.AlgebraicTopology.Quasicategory.CotangentComplex.Augmented
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Canon.Models.NatGammaTensor
import Canon.Models.NatOrderTensor
import Canon.QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

namespace OperadMonoidalStructureSanity

variable {C D O O' : SSet.{u}}

/-- Every edge is `𝟙`-coCartesian. -/
theorem cocartesian_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨{ l := τ
                        fac_left := by simpa only [Category.comp_id] using sq.w.symm
                        fac_right := by simp only [Category.comp_id] }⟩⟩

/-- The commutative ∞-operad `𝟙 : N(Fin∗) ⟶ N(Fin∗)` (HA Example 2.1.1.18). -/
theorem operad_id : IsInfinityOperad (𝟙 finPointedNerve.{u}) := by
  refine ⟨MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, cocartesian_id g⟩, ?_, ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa only [Category.comp_id] using h₀, by simp only [Category.comp_id],
      fun i => ⟨τ i, by simpa only [Category.comp_id] using hσ i, by simp only [Category.comp_id],
        hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl,
        cocartesian_id _⟩⟩

/-- A `q`-coCartesian edge is locally `q`-coCartesian. -/
theorem locallyCocartesian_of_cocartesian {X : SSet.{u}} {q : C ⟶ X} {e : C _⦋1⦌}
    (he : IsCocartesianEdge q e) : IsLocallyCocartesianEdge q e := by
  intro n σ τ hσ sq
  have sq' : CommSq (σ ≫ pullback.fst _ _) Λ[n + 2, 0].ι q (τ ≫ yonedaEquiv.symm (q.app _ e)) :=
    ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨⟨l⟩⟩ := he n _ _ (by
    change (pullback.fst q (yonedaEquiv.symm (q.app _ e))).app _ (σ.app _ _) = e
    rw [hσ, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]) sq'
  have h1 : pullback.lift l.l τ l.fac_right ≫ pullback.fst _ _ = l.l := pullback.lift_fst _ _ _
  have h2 : pullback.lift l.l τ l.fac_right ≫ pullback.snd _ _ = τ := pullback.lift_snd _ _ _
  exact ⟨⟨{ l := pullback.lift l.l τ l.fac_right
            fac_left := pullback.hom_ext (by simp only [Category.assoc, h1, l.fac_left])
              (by simp only [Category.assoc, h2, sq.w])
            fac_right := h2 }⟩⟩

/-- `ofPartial f` extends `f` by `∗ ↦ ∗`. -/
theorem toFun_ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) (x : Option (Fin m)) :
    (FinPointed.ofPartial f).hom.toFun x = x.bind f := rfl

/-- `𝟙` is a categorical fibration. -/
theorem isofibration_id (X : SSet.{u}) : IsIsofibration (𝟙 X) :=
  ⟨MorphismProperty.id_mem _ _, fun _ e he hi => ⟨e, he, rfl, hi⟩⟩

/-- `yonedaEquiv.symm g` sends the vertex `0` of `Δ¹` to the source of `g`. -/
theorem yonedaEquiv_symm_app_zero {X : SSet.{u}} (g : X _⦋1⦌) :
    (yonedaEquiv.symm g).app _ (stdSimplex.obj₀Equiv.symm 0) = X.δ 1 g := by
  change X.map _ g = X.map _ g
  have h : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌).down = SimplexCategory.δ 1 := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
  rw [h]

/-- `yonedaEquiv.symm g` sends the vertex `1` of `Δ¹` to the target of `g`. -/
theorem yonedaEquiv_symm_app_one {X : SSet.{u}} (g : X _⦋1⦌) :
    (yonedaEquiv.symm g).app _ (stdSimplex.obj₀Equiv.symm 1) = X.δ 0 g := by
  change X.map _ g = X.map _ g
  have h : (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌).down = SimplexCategory.δ 0 := by
    apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
  rw [h]

/-- The fibre of `𝟙 X` over `x` maps to `X` constantly at `x`. -/
theorem fst_fiber_id {X : SSet.{u}} (x : X _⦋0⦌) :
    pullback.fst (𝟙 X) (const x) = (const x : fiber (𝟙 X) x ⟶ X) := by
  rw [← Category.comp_id (pullback.fst _ _), pullback.condition, comp_const]

/-- The active map `⟨n⟩ → ⟨1⟩` is active. -/
theorem isActive_fold (n : ℕ) : FinPointed.IsActive (FinPointed.fold n) := by
  rintro (_ | i) h
  · rfl
  · exact absurd h (Option.some_ne_none (0 : Fin 1))

/-- The vertices of `largestWith X 0 R` are those satisfying `R`. -/
theorem mem_largestWith_zero_iff {X : SSet.{u}} {R : X _⦋0⦌ → Prop} (x : X _⦋0⦌) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) ↔ R x := by
  constructor
  · intro h
    rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
    obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
    exact hA x hs
  · intro hx
    have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
      refine le_sSup fun s hs => ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
      obtain ⟨g, rfl⟩ := hs
      obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simpa only [op_id, Functor.map_id_apply] using hx
    exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- Test (HA Example 2.1.2.18): the `N(Fin∗)`-monoidal ∞-categories are exactly the symmetric
monoidal ∞-categories. -/
theorem isOMonoidal_id_iff (p : C ⟶ finPointedNerve.{u}) :
    IsOMonoidal (𝟙 finPointedNerve.{u}) p ↔ IsSymmetricMonoidalInfinityCategory p := by
  constructor
  · intro h
    exact ⟨h.cocartesian, by simpa only [Category.comp_id] using h.totalOperad⟩
  · rintro ⟨hc, ho⟩
    exact ⟨operad_id, hc, by simpa only [Category.comp_id] using ho,
      fun e he => ⟨he.1, cocartesian_id _⟩⟩

/-- Degenerate case: `𝟙 : O^⊗ ⟶ O^⊗` is `O`-monoidal for every ∞-operad `O^⊗`. -/
theorem isOMonoidal_self {pO : O ⟶ finPointedNerve.{u}} (hO : IsInfinityOperad pO) :
    IsOMonoidal pO (𝟙 O) :=
  ⟨hO, ⟨MorphismProperty.id_mem _ _, fun _ g hg => ⟨g, hg, rfl, cocartesian_id g⟩⟩,
    by simpa only [Category.id_comp] using hO,
    fun e he => by simpa only [NatTrans.id_app, id_apply, Category.id_comp] using he⟩

/-- Agreement: `IsOMonoidal` is `SSet.IsCocartesianFibrationOfOperads` (…CotangentComplex.Augmented)
together with its standing hypothesis that `O^⊗` is an ∞-operad. -/
theorem isOMonoidal_iff_isCocartesianFibrationOfOperads (pO : O ⟶ finPointedNerve.{u})
    (q : C ⟶ O) :
    IsOMonoidal pO q ↔ IsInfinityOperad pO ∧ IsCocartesianFibrationOfOperads pO q :=
  ⟨fun h => ⟨h.operad, h.cocartesian, h.totalOperad, h.inert⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A functor induced by `g` comes with a `p`-coCartesian edge over `g` out of each object. -/
theorem IsFibreTransport.exists_cocartesian {p : C ⟶ O} {g : O _⦋1⦌} {x y : O _⦋0⦌}
    {F : fiber p x ⟶ fiber p y} (h : IsFibreTransport p g F) (c : (fiber p x) _⦋0⦌) :
    ∃ e : C _⦋1⦌, IsCocartesianEdge p e ∧ p.app _ e = g := by
  obtain ⟨H, -, -, hH, hc⟩ := h
  refine ⟨_, hc c, ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, hH, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

/-- Instance: along any edge `g : x → y` of `O^⊗`, every functor between the fibres of
`𝟙 : O^⊗ ⟶ O^⊗` (points) is a functor induced by `g`: the homotopy is `g` itself. -/
theorem isFibreTransport_id {X : SSet.{u}} (g : X _⦋1⦌) {x y : X _⦋0⦌} (hx : X.δ 1 g = x)
    (hy : X.δ 0 g = y) (F : fiber (𝟙 X) x ⟶ fiber (𝟙 X) y) : IsFibreTransport (𝟙 X) g F := by
  refine ⟨snd _ _ ≫ yonedaEquiv.symm g, ?_, ?_, Category.comp_id _, fun c => cocartesian_id _⟩
  · rw [lift_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, hx, fst_fiber_id]
  · rw [lift_snd_assoc, const_comp, yonedaEquiv_symm_app_one, hy, fst_fiber_id, comp_const]

/-- Instance: over `Comm^⊗ = N(Fin∗)` with `p = 𝟙`, every functor `C^⊗_⟨2⟩ → C^⊗_⟨1⟩` is a tensor
functor `⊗_f` of the multimorphism `f : ⟨2⟩ → ⟨1⟩`. -/
theorem isOperadTensorFunctor_fold (F : fiber (𝟙 finPointedNerve.{u}) (finStarVertex 2) ⟶
    fiber (𝟙 finPointedNerve.{u}) (finStarVertex 1)) :
    IsOperadTensorFunctor (𝟙 _) (𝟙 _) (finStarEdge (FinPointed.fold 2)) F :=
  ⟨⟨isActive_fold 2, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩, isFibreTransport_id _
    (by exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (by exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)) F⟩

/-- Non-instance: no functor is a tensor functor `⊗_ρ` of the inert `ρ¹ : ⟨2⟩ → ⟨1⟩`, which is
not a multimorphism. -/
theorem not_isOperadTensorFunctor_rho (p : C ⟶ finPointedNerve.{u}) {x y : finPointedNerve.{u} _⦋0⦌}
    (F : fiber p x ⟶ fiber p y) :
    ¬ IsOperadTensorFunctor (𝟙 _) p (finStarEdge (FinPointed.proj 2 0)) F := fun h => by
  have hact : FinPointed.IsActive (FinPointed.proj 2 0) := h.1.1
  exact absurd (hact (some 1) (by
    simp only [FinPointed.proj, Fin.isValue, toFun_ofPartial, Option.bind_some, one_ne_zero,
      ↓reduceIte])) (by simp only [Fin.isValue, reduceCtorEq, not_false_eq_true])

/-- In the terminal symmetric monoidal ∞-category `N(Fin∗)`, `⟨1⟩` is the unit. -/
theorem isMonoidalUnitObject_id :
    IsMonoidalUnitObject (𝟙 finPointedNerve.{u}) (finStarVertex 1) :=
  ⟨_, cocartesian_id _, rfl, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- Non-instance: in `N(Fin∗)`, `⟨2⟩` is not the unit (the unit lies over `⟨1⟩`). -/
theorem not_isMonoidalUnitObject_two :
    ¬ IsMonoidalUnitObject (𝟙 finPointedNerve.{u}) (finStarVertex 2) := by
  rintro ⟨e, -, he, h0⟩
  have h : finPointedNerve.{u}.δ 0 e = finStarVertex 1 := by
    rw [show e = finStarEdge (FinPointed.fold 0) from he]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have := congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed))
    (h.symm.trans h0)
  exact absurd this (by decide : (1 : ℕ) ≠ 2)

/-- A unit object lies in the underlying ∞-category, the fibre over `⟨1⟩`. -/
theorem IsMonoidalUnitObject.app_eq {p : C ⟶ finPointedNerve.{u}} {u : C _⦋0⦌}
    (h : IsMonoidalUnitObject p u) : p.app _ u = finStarVertex 1 := by
  obtain ⟨e, -, he, rfl⟩ := h
  exact (δ_naturality_apply p 0 e).trans (by
    rw [he]; exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- Every symmetric monoidal ∞-category has a unit object: the fibre over `⟨0⟩` has a vertex, and
the active map `⟨0⟩ → ⟨1⟩` has a coCartesian lift that starts there. -/
theorem exists_isMonoidalUnitObject {p : C ⟶ finPointedNerve.{u}}
    (hp : IsSymmetricMonoidalInfinityCategory p) : ∃ u, IsMonoidalUnitObject p u := by
  obtain ⟨x, -, hx, -⟩ := hp.2.2.2.2 0 Fin.elim0 fun i => i.elim0
  obtain ⟨f, -, hf, hc⟩ := hp.1.2 x (finStarEdge (FinPointed.fold 0))
    ((ULift.ext _ _ (ComposableArrows.ext₀ rfl) :
      finPointedNerve.δ 1 (finStarEdge (FinPointed.fold 0)) = finStarVertex 0).trans hx.symm)
  exact ⟨_, f, hc, hf, rfl⟩

section NatAddition

open NatGammaTensor

/-- The object over `⟨0⟩` of the natural numbers under addition. -/
def natEmptyObj : natGamma.Elements := ⟨FinPointed.of 0, Fin.elim0⟩

/-- The map from the object over `⟨0⟩` to the number `0`, over the active map `⟨0⟩ → ⟨1⟩`. -/
def natUnitHom : natEmptyObj ⟶ unitObj 0 :=
  ⟨FinPointed.fold 0, by
    funext j
    fin_cases j
    change push (FinPointed.fold 0) Fin.elim0 0 = 0
    exact Fin.sum_univ_zero _⟩

/-- Example: the natural numbers under addition, the nerve of the category of elements of
`⟨n⟩ ↦ ℕⁿ`, form a symmetric monoidal ∞-category whose underlying ∞-category is the discrete set
`ℕ`. Its unit objects are exactly the number `0`: a unit object exists, it is unique, and no other
number is one. -/
theorem isMonoidalUnitObject_natProj_iff :
    IsSymmetricMonoidalInfinityCategory natProj ∧ ∀ u : natTotal _⦋0⦌,
      IsMonoidalUnitObject natProj u ↔ u = constSimplex (unitObj 0) (op ⦋0⦌) := by
  refine ⟨QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.isSymmetricMonoidal_natProj,
    fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨e, -, he, rfl⟩
    obtain ⟨x, -, h1⟩ := edge_over (FinPointed.fold 0) e he
    have h2 : push (FinPointed.fold 0) x = fun _ => 0 := funext fun j => Fin.sum_univ_zero _
    exact ULift.ext _ _ (ComposableArrows.ext₀ (h1.trans (by rw [h2]; rfl)))
  · rintro rfl
    exact ⟨edgeOf natUnitHom, isCocartesianEdge_elemProj _, edgeOf_proj natUnitHom,
      ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- Non-example in the underlying ∞-category: the number `1` lies over `⟨1⟩`, as a unit object
must, and is not a unit object of the natural numbers under addition. -/
theorem not_isMonoidalUnitObject_natProj_one :
    natProj.app _ (constSimplex (unitObj 1) (op ⦋0⦌)) = finStarVertex 1 ∧
      ¬ IsMonoidalUnitObject natProj (constSimplex (unitObj 1) (op ⦋0⦌)) := by
  refine ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), fun h => ?_⟩
  have h1 := congrArg (fun s : natTotal _⦋0⦌ => total (s.down.obj 0))
    ((isMonoidalUnitObject_natProj_iff.2 _).1 h)
  exact one_ne_zero ((total_unitObj 1).symm.trans (h1.trans (total_unitObj 0)))

end NatAddition

section OrderedNatAddition

open NatOrderTensor

/-- Example with edges that are not coCartesian: the ordered natural numbers under addition form a
symmetric monoidal ∞-category whose underlying ∞-category is the nerve of the ordered set `ℕ`
(`NatOrderTensor.leProj`; an edge from `(a₁, …, aₘ)` to `(b₁, …, bₙ)` over `f : ⟨m⟩ → ⟨n⟩` exists
when the sum of the `aᵢ` with `f i = j` is at most `bⱼ` for all `j`, and it is coCartesian when
these are equalities). Its unit objects are exactly the number `0`. -/
theorem isMonoidalUnitObject_leProj_iff :
    IsSymmetricMonoidalInfinityCategory leProj ∧ ∀ u : leTotal _⦋0⦌,
      IsMonoidalUnitObject leProj u ↔ u = leVertex (single 0) := by
  refine ⟨isSymmetricMonoidal_leProj, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨e, hc, he, rfl⟩
    obtain ⟨a, b, f, hf, rfl⟩ := exists_leEdge_eq _ e he
    have hb : b = fun _ => 0 := ((isCocartesianEdge_leEdge_iff f).1 hc).trans (by
      rw [hf]
      exact funext fun j => Fin.sum_univ_zero _)
    exact ULift.ext _ _ (ComposableArrows.ext₀ (congrArg (NatOrderTensor.Family.mk _) hb))
  · rintro rfl
    exact ⟨leEdge (fromEmpty 0),
      (isCocartesianEdge_leEdge_iff _).2 (funext fun j => (Fin.sum_univ_zero _).symm),
      leProj_leEdge _, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- The edge of a unit object has to be coCartesian: in the ordered natural numbers under addition
the number `1` is the target of an edge over the active map `⟨0⟩ → ⟨1⟩`, the edge of `0 ≤ 1`, and
it is not a unit object. -/
theorem exists_edge_and_not_isMonoidalUnitObject_leProj_one :
    (∃ e : leTotal _⦋1⦌, leProj.app _ e = finStarEdge (FinPointed.fold 0) ∧
      leTotal.δ 0 e = leVertex (single 1)) ∧
      ¬ IsMonoidalUnitObject leProj (leVertex (single 1)) := by
  refine ⟨⟨leEdge (fromEmpty 1), leProj_leEdge _, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩,
    fun h => ?_⟩
  have h1 : single 1 = single 0 := congrArg (fun z : leTotal _⦋0⦌ => z.down.obj 0)
    ((isMonoidalUnitObject_leProj_iff.2 _).1 h)
  exact one_ne_zero (congrFun (eq_of_heq (NatOrderTensor.Family.mk.inj h1).2) (0 : Fin 1))

end OrderedNatAddition

/-- Agreement: `N(Fin∗)`-monoidal functors are the library's symmetric monoidal functors. -/
theorem isOMonoidalFunctor_id_iff (p : C ⟶ finPointedNerve.{u}) (q : D ⟶ finPointedNerve.{u})
    (F : C ⟶ D) : IsOMonoidalFunctor (𝟙 _) p q F ↔ IsSymmetricMonoidalFunctor p q F := by
  constructor
  · rintro ⟨hF, -, hc⟩
    exact ⟨hF, fun e _ he => hc e he⟩
  · rintro ⟨hF, hc⟩
    refine ⟨hF, fun e he => ⟨?_, ?_⟩, fun e he => hc e trivial he⟩
    · have hq : q.app _ (F.app _ e) = p.app _ e :=
        congrArg (fun φ : C ⟶ finPointedNerve.{u} => φ.app (op ⦋1⦌) e) hF
      change FinPointed.inert (q.app _ (F.app _ e)).down.hom
      rw [hq]
      exact he.1
    · simpa only [Category.comp_id] using
        hc e trivial (by simpa only [Category.comp_id] using he.2)

/-- The identity functor is `O`-monoidal. -/
theorem isOMonoidalFunctor_id (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) :
    IsOMonoidalFunctor pO p p (𝟙 C) :=
  ⟨Category.id_comp p, fun _ he => he, fun _ he => he⟩

/-- `Fun^⊗_O(C, D)` is full on the `O`-monoidal functors. -/
theorem mem_oMonoidalFunctors_iff (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) (q : D ⟶ O)
    (v : (relativeFunctorSpace p q) _⦋0⦌) :
    v ∈ (oMonoidalFunctors pO p q).obj (op ⦋0⦌) ↔
      IsOMonoidalFunctor pO p q (relativeFunctorSpace.toHom v) :=
  mem_largestWith_zero_iff v

/-- Agreement: `Alg_{O'/N(Fin∗)}(C)` is `Alg_{O'}(C)` (`SSet.operadAlgebras`). -/
theorem operadAlgebrasOver_id (α : O' ⟶ finPointedNerve.{u}) (p : C ⟶ finPointedNerve.{u}) :
    operadAlgebrasOver (𝟙 _) α p = operadAlgebras α p := by
  simp only [operadAlgebrasOver, operadAlgebras, inertPreservingFunctors, Category.comp_id]

/-- Agreement: `CAlg(C)` is `Alg_{Comm}(C)`, the algebras over the commutative ∞-operad. -/
theorem operadCommAlgebras_eq (p : C ⟶ finPointedNerve.{u}) :
    operadCommAlgebras p = operadAlgebras (𝟙 finPointedNerve.{u}) p :=
  operadAlgebrasOver_id _ p

/-- Agreement: `Alg_{/O}(C)` is `SSet.algebraObjects` (…Operad.QuasiUnital). -/
theorem operadAlgebrasOver_id_eq_algebraObjects (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O) :
    operadAlgebrasOver pO (𝟙 O) q = algebraObjects q pO := by
  simp only [operadAlgebrasOver, algebraObjects, Category.id_comp]

/-- Agreement: `CAlg(C)` is `SSet.commAlgebraObjects` (…Monad.Module). -/
theorem operadCommAlgebras_eq_commAlgebraObjects (q : C ⟶ finPointedNerve.{u}) :
    (operadCommAlgebras q : SSet.{u}) = commAlgebraObjects q := by
  simp only [operadCommAlgebras, operadAlgebrasOver, commAlgebraObjects, operadAlgebras,
    inertPreservingFunctors,
    Category.comp_id]

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F` is `F`. -/
theorem toHom_vertexOfHom {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← SSet.yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Degenerate case: `Alg_{/O}(O)` contains the identity, i.e. the vertex `𝟙 O` of
`Fun_{O^⊗}(O^⊗, O^⊗)` lies in `operadAlgebrasOver pO (𝟙 O) (𝟙 O)`. -/
theorem id_mem_operadAlgebrasOver_self (pO : O ⟶ finPointedNerve.{u}) :
    vertexOfHom (𝟙 O) (Category.id_comp (𝟙 O)) ∈
      (operadAlgebrasOver pO (𝟙 O) (𝟙 O)).obj (op ⦋0⦌) := by
  rw [operadAlgebrasOver, edgePreservingFunctors, mem_largestWith_zero_iff, toHom_vertexOfHom]
  exact fun e he => he

/-- Test (HA Remark 2.4.2.10, one half): an `E`-monoid for `E = O^⊗` (`f = 𝟙`) is an
`O`-monoid. -/
theorem isOperadMonoid_of_isApproximationMonoid {pO : O ⟶ finPointedNerve.{u}} {M : O ⟶ C}
    (h : IsApproximationMonoid pO (𝟙 O) M) : IsOperadMonoid pO M :=
  fun n x a ha hx hlegs => h O (𝟙 O) (𝟙 O) (Category.id_comp _)
    (DwyerKanSanity.isWeakCategoricalEquivalence_id O) (isofibration_id O) n x a ha hx
    fun i => ⟨(hlegs i).1, by simpa only [Category.id_comp, NatTrans.id_app, id_apply] using
      locallyCocartesian_of_cocartesian (hlegs i).2⟩

/-- Instance: every functor into the terminal ∞-category `Δ[0]` is an `O`-monoid. -/
theorem isOperadMonoid_stdSimplex (pO : O ⟶ finPointedNerve.{u}) (M : O ⟶ Δ[0]) :
    IsOperadMonoid pO M :=
  fun _ _ _ _ _ _ => CommMonSanity.isProductCone_of_isTerminal stdSimplex.isTerminalObj₀ _

/-- Non-instance (`n = 0`): the constant functor `N(Fin∗) → N(0 < 1)` at `0`, which is not terminal,
is not an `O`-monoid over `Comm^⊗` (it must send `⟨0⟩` to a final object). -/
theorem not_isOperadMonoid_const_bot :
    ¬ IsOperadMonoid (𝟙 finPointedNerve.{u})
      (const (nerveEquiv.symm (ULift.up 0)) : _ ⟶ nerve CommMonSanity.Two.{u}) := fun h =>
  CommMonSanity.not_isProductCone_bot _ rfl
    (h 0 (finStarVertex 0) Fin.elim0 (fun i => i.elim0) rfl (fun i => i.elim0))

/-- Instance: every functor into the terminal ∞-category `Δ[0]` is an `E`-monoid. -/
theorem isApproximationMonoid_stdSimplex (pO : O ⟶ finPointedNerve.{u}) (f : D ⟶ O)
    (M : D ⟶ Δ[0]) : IsApproximationMonoid pO f M :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    CommMonSanity.isProductCone_of_isTerminal stdSimplex.isTerminalObj₀ _

/-- Non-instance: the constant functor `N(Fin∗) → N(0 < 1)` at `0` is not an `E`-monoid for
`E = Comm^⊗` (it is not an `O`-monoid). -/
theorem not_isApproximationMonoid_const_bot :
    ¬ IsApproximationMonoid (𝟙 finPointedNerve.{u}) (𝟙 _)
      (const (nerveEquiv.symm (ULift.up 0)) : _ ⟶ nerve CommMonSanity.Two.{u}) := fun h =>
  not_isOperadMonoid_const_bot (isOperadMonoid_of_isApproximationMonoid h)

/-- `Mon_O(C)` is full on the `O`-monoids. -/
theorem mem_operadMonoids_iff (pO : O ⟶ finPointedNerve.{u}) (v : ((ihom O).obj C) _⦋0⦌) :
    v ∈ (operadMonoids pO C).obj (op ⦋0⦌) ↔ IsOperadMonoid pO (homOfVertex v) :=
  mem_largestWith_zero_iff v

/-- `Mon_E(C)` is full on the `E`-monoids. -/
theorem mem_approximationMonoids_iff (pO : O ⟶ finPointedNerve.{u}) (f : D ⟶ O)
    (v : ((ihom D).obj C) _⦋0⦌) :
    v ∈ (approximationMonoids pO f C).obj (op ⦋0⦌) ↔ IsApproximationMonoid pO f (homOfVertex v) :=
  mem_largestWith_zero_iff v

end OperadMonoidalStructureSanity

end
