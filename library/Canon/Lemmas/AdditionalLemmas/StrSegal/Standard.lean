import Canon.Lemmas.AdditionalLemmas.PBordSegal.Standard
import Canon.Lemmas.AdditionalLemmas.StrSegal.Change

/-!
# Families of structured bordisms with fixed intervals

The families of structured bordisms with fixed separated intervals which do not change, together
with their structure, along the interiors of their intervals in one direction.

## Main definitions

* `AdditionalLemmas.StrSegal.IsProduct`: the families that do not change along their intervals.
* `AdditionalLemmas.StrSegal.standard`: the simplicial subset of these families with fixed intervals.

## Main results

* `AdditionalLemmas.StrSegal.isWeakEquivalence_standard`: its inclusion is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle AdditionalLemmas.PBordSegal Set
  Filter Topology
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.StrSegal

variable {r n d l m : ℕ} {k k' : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Along its intervals a family that does not change there has constant vertical tangent spaces. -/
theorem verticalSpace_le_of_isProduct {i : Fin d} {σ : PBordSimplex r n d k l}
    (h : PBordSegal.IsProduct i σ) {c : Fin (k i + 1)} {x : Total r d l} (hx : x ∈ σ.M)
    (hxc : x.2.1 i ∈ Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2)) {t : ℝ}
    (ht : t ∈ Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2)) :
    verticalSpace σ.M x ≤ verticalSpace σ.M (x.1, Function.update x.2.1 i t, x.2.2) := by
  intro v hv
  rw [mem_verticalSpace_iff] at hv ⊢
  let u : Ambient r d l := (0, Pi.single i (t - x.2.1 i), 0)
  have hu : ∀ y : Total r d l, y.toAmbient + u =
      Total.toAmbient (y.1, Function.update y.2.1 i (y.2.1 i + (t - x.2.1 i)), y.2.2) := fun y => by
    refine Prod.ext (add_zero _) (Prod.ext (funext fun j => ?_) (add_zero _))
    change y.2.1 j + (Pi.single i (t - x.2.1 i) : Fin d → ℝ) j = Function.update y.2.1 i _ j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hc : ∀ g : ExtSimplex l → ℝ, ExtSimplex.IsSmooth g →
      Continuous fun y : Total r d l => g y.2.2 := fun g ⟨G, hG, hGg⟩ =>
    (hG.continuous.comp (by fun_prop : Continuous fun y : Total r d l => y.2.2.1)).congr
      fun y => hGg y.2.2
  have ha := hc _ ((σ.I i).smooth_a c)
  have hb := hc _ ((σ.I i).smooth_b c)
  have hi : Continuous fun y : Total r d l => y.2.1 i := by fun_prop
  have hU : {y : Total r d l | y ∈ σ.M → y.toAmbient + u ∈ Total.toAmbient '' σ.M} ∈ 𝓝 x := by
    have h₁ := (ha.tendsto x).eventually_lt (hi.tendsto x) hxc.1
    have h₂ := (hi.tendsto x).eventually_lt (hb.tendsto x) hxc.2
    have h₃ := (ha.tendsto x).eventually_lt ((hi.add_const (t - x.2.1 i)).tendsto x)
      (by simpa using ht.1)
    have h₄ := ((hi.add_const (t - x.2.1 i)).tendsto x).eventually_lt (hb.tendsto x)
      (by simpa using ht.2)
    filter_upwards [h₁, h₂, h₃, h₄] with y h₁ h₂ h₃ h₄ hy
    exact ⟨_, h c y hy _ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩, (hu y).symm⟩
  rw [Total.isInducing_toAmbient.nhds_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨c', G, -, hG, -⟩ := exists_equation σ hx
  have hv' := map_mem_tangentSpace hG ⟨x, hx, rfl⟩ (N := Total.toAmbient '' σ.M)
    (f := fun e => e + u) ((hasFDerivAt_id _).add_const u) (by
      filter_upwards [hW] with y hy hyM
      obtain ⟨y, hyM, rfl⟩ := hyM
      exact hWU hy hyM) hv
  rw [hu x, add_sub_cancel] at hv'
  exact hv'

/-- Along its intervals a family that does not change there has constant vertical tangent spaces. -/
theorem verticalSpace_update {i : Fin d} {σ : PBordSimplex r n d k l}
    (h : PBordSegal.IsProduct i σ) {c : Fin (k i + 1)} {x : Total r d l} (hx : x ∈ σ.M)
    (hxc : x.2.1 i ∈ Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2)) {t : ℝ}
    (ht : t ∈ Ioo ((σ.I i).a c x.2.2) ((σ.I i).b c x.2.2)) :
    verticalSpace σ.M (x.1, Function.update x.2.1 i t, x.2.2) = verticalSpace σ.M x := by
  refine le_antisymm ?_ (verticalSpace_le_of_isProduct h hx hxc ht)
  have h' := verticalSpace_le_of_isProduct h (h c x hx t hxc ht) (c := c) (t := x.2.1 i)
    (by simpa using ht) hxc
  simpa using h'

/-- The family and its structure do not change along the interiors of the intervals in the direction
`i`. -/
def IsProduct (i : Fin d) (σ : StrSimplex F E r n d k l) : Prop :=
  PBordSegal.IsProduct i σ.toPBordSimplex ∧ ∀ (c : Fin (k i + 1)) (x y : σ.M) (t : ℝ),
    x.1.2.1 i ∈ Ioo ((σ.I i).a c x.1.2.2) ((σ.I i).b c x.1.2.2) →
      t ∈ Ioo ((σ.I i).a c x.1.2.2) ((σ.I i).b c x.1.2.2) →
        y.1 = (x.1.1, Function.update x.1.2.1 i t, x.1.2.2) → hat σ y = hat σ x

/-- Such families are kept by changes of the parameters. -/
theorem IsProduct.spatial {i : Fin d} {σ : StrSimplex F E r n d k l} (h : IsProduct i σ)
    (f : Fin (m + 1) → Fin (l + 1)) : IsProduct i (σ.spatial f) := by
  refine ⟨fun c x hx t => h.1 c _ hx t, fun c x y t hx ht hy => funext fun v => ?_⟩
  exact (hat_spatial σ f y v).trans ((congrFun (h.2 c ⟨Total.map f x.1, x.2⟩
    ⟨Total.map f y.1, y.2⟩ t hx ht (congrArg (Total.map f) hy)) v).trans (hat_spatial σ f x v).symm)

/-- The families with the fixed intervals `J` that do not change, with their structure, along the
interiors of the intervals in the direction `i`. -/
def standard (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (E : X → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (r n : ℕ) (i : Fin d)
    (K : (Fin d → SimplexCategory)ᵒᵖ) (J : ∀ j, IntSimplex (K.unop j).len 0) :
    ((PBordStrV F E r n d).obj K).Subcomplex where
  obj L := {σ : StrSimplex F E r n d (fun j => (K.unop j).len) L.unop.len |
    σ.I = (fun j => (J j).spatial fun _ => 0) ∧ IsProduct i σ}
  map {L L'} f := by
    rintro (σ : StrSimplex F E r n d _ _) ⟨hI, hσ⟩
    refine ⟨funext fun j => ?_, hσ.spatial _⟩
    change (σ.I j).spatial _ = _
    rw [hI, ← IntSimplex.spatial_comp]
    rfl

/-- The image of a point that moves along the `i`-th coordinate. -/
theorem changeTotal_update {i : Fin d} {φ : Fin d → ℝ → ExtSimplex l → ℝ} (x : Total r d l)
    (t : ℝ) :
    changeTotal i φ (fun _ s => s) (x.1, Function.update x.2.1 i t, x.2.2) =
      (x.1, Function.update (fun j => φ j (x.2.1 j) x.2.2) i (φ i t x.2.2), x.2.2) :=
  Prod.ext rfl (Prod.ext (funext fun j =>
    Function.apply_update (fun j y => φ j y x.2.2) x.2.1 i t j) rfl)

/-- The pullback of a family does not change along its intervals if this holds without the structure
and the structure of the family does not change there. -/
theorem isProduct_strChange {i : Fin d} {σ : StrSimplex F E r n d k l}
    {K : ∀ j, IntSimplex (k' j) m} {φ : Fin d → ℝ → ExtSimplex m → ℝ}
    {γ : ℝ → ExtSimplex m → ExtSimplex l} {h : IsChange i σ.I K φ γ}
    {hs : IsSteady σ.toPBordSimplex h} (hp : PBordSegal.IsProduct i (change σ.toPBordSimplex h))
    (hh : ∀ (c : Fin (k' i + 1)) (x y : (change σ.toPBordSimplex h).M) (t : ℝ),
      x.1.2.1 i ∈ Ioo ((K i).a c x.1.2.2) ((K i).b c x.1.2.2) →
        t ∈ Ioo ((K i).a c x.1.2.2) ((K i).b c x.1.2.2) →
          y.1 = (x.1.1, Function.update x.1.2.1 i t, x.1.2.2) →
            hat σ ⟨changeTotal i φ γ y.1, y.2.2⟩ = hat σ ⟨changeTotal i φ γ x.1, x.2.2⟩) :
    IsProduct i (strChange σ h hs) := by
  refine ⟨hp, fun c x y t hx ht hy => funext fun v => ?_⟩
  have hv : verticalSpace (change σ.toPBordSimplex h).M y =
      verticalSpace (change σ.toPBordSimplex h).M x := by
    rw [hy]
    exact verticalSpace_update hp x.2 hx ht
  exact (congrFun (hh c x y t hx ht hy) _).trans (congrArg _ (congrArg (proj · v) hv))

/-- The identity changes nothing. -/
theorem strChange_eq_self {i : Fin d} {σ : StrSimplex F E r n d k l} {K : ∀ j, IntSimplex (k j) l}
    {φ : Fin d → ℝ → ExtSimplex l → ℝ} {h : IsChange i σ.I K φ fun _ s => s}
    {hs : IsSteady σ.toPBordSimplex h} (hK : K = σ.I) (hφ : ∀ j x s, φ j x s = x) :
    strChange σ h hs = σ :=
  StrSimplex.ext_total (change_eq_self (h := h) hK hφ) fun q hq hq' =>
    (hat_congr σ (x := ⟨changeTotal i φ (fun _ s => s) q.1, hq.1.2⟩) (y := ⟨q.1, hq'.1⟩)
      (Prod.ext rfl (Prod.ext (funext fun j => hφ j _ _) rfl)) q.2).trans (hat_eq_total σ ⟨q, hq'⟩)

/-! ### The move to fixed intervals -/

/-- A coordinate does not fall while it moves towards stairs. -/
theorem deriv_move_nonneg {N : ℕ} {u w p : Fin (N + 1) → ℝ}
    (h : ∀ c : Fin N, w c.castSucc < u c.succ) (hp : Monotone p) {t : ℝ} (ht : t ∈ Icc 0 1)
    (x : ℝ) : 0 ≤ deriv (fun x => (1 - t) * x + t * stairs u w p x) x := by
  have hd := hasDerivAt_stairs u w p x
  rw [(((hasDerivAt_id' x).const_mul (1 - t)).fun_add
    (hd.differentiableAt.hasDerivAt.const_mul t)).deriv, mul_one]
  exact add_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ht.1 (deriv_stairs_nonneg h hp x))

section Straighten

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (i : Fin d)
  {T : ∀ j, IntSimplex (k j) l} (hT : ∀ j, IsSeparated (T j)) (σ : StrSimplex F E r n d k l)

/-- The move to fixed intervals does not fall. -/
theorem isSteady_straighten (σ : PBordSimplex r n d k l) :
    IsSteady σ (isChange_of_isMove (fun j => isMove_height hτ (σ.I j) (T j) (hT j)) i) :=
  isSteady_of_deriv_nonneg fun q _ j => deriv_move_nonneg
    (fun c => (isSeparated_shrink (σ.I j)).mix (hT j) _ _ _ c.castSucc_lt_succ q.2)
    (StrictMono.monotone fun c c' h =>
      dividingPoint_lt (σ.I j) (Nat.succ_lt_succ h) (by omega) h.le q.2)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _

/-- The move of a structured family to the intervals `T`, in all directions. -/
def straighten : StrSimplex F E r n d k l :=
  strChange σ (isChange_of_isMove (fun j => isMove_height hτ (σ.I j) (T j) (hT j)) i)
    (isSteady_straighten hτ i hT σ.toPBordSimplex)

/-- The move begins with the family itself. -/
theorem straighten_zero : straighten (ExtSimplex.isSmooth_const 0) i hT σ = σ :=
  strChange_eq_self (congrArg PBordSimplex.I (PBordSegal.straighten_zero i hT σ.toPBordSimplex))
    fun j x s => by simp [height, Real.smoothTransition.zero_of_nonpos]

/-- At the end of the move the family does not change along the interiors of its intervals. -/
theorem isProduct_straighten_one :
    IsProduct i (straighten (ExtSimplex.isSmooth_const 1) i hT σ) := by
  refine isProduct_strChange (PBordSegal.isProduct_straighten_one i hT σ.toPBordSimplex)
    fun c x y t hx ht hy => funext (hat_congr σ ?_)
  rw [moving_one] at hx ht
  have e : ∀ y ∈ Ioo ((T i).a c x.1.2.2) ((T i).b c x.1.2.2),
      height (ExtSimplex.isSmooth_const 1) (σ.I i) (T i) y x.1.2.2 =
        dividingPoint (σ.I i) (c + 1) (k i + 2) c x.1.2.2 := fun y hy => by
    rw [height_one]
    exact stairs_eq (fun c => ((T i).lt c _).le) (fun c => hT i _ _ c.castSucc_lt_succ _)
      (Ioo_subset_Icc_self hy)
  change changeTotal i _ _ y.1 = changeTotal i _ _ x.1
  rw [hy]
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  change height (ExtSimplex.isSmooth_const 1) (σ.I j) (T j) (Function.update x.1.2.1 i t j) _ =
    height (ExtSimplex.isSmooth_const 1) (σ.I j) (T j) (x.1.2.1 j) _
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, e t ht, e _ hx]
  · rw [Function.update_of_ne hj]

/-- The move depends on the intervals `T` alone. -/
theorem straighten_congr {T' : ∀ j, IntSimplex (k j) l} (hT' : ∀ j, IsSeparated (T' j))
    (h : T = T') : straighten hτ i hT σ = straighten hτ i hT' σ := by
  subst h
  rfl

/-- The move is natural in the parameters. -/
theorem spatial_straighten (f : Fin (m + 1) → Fin (l + 1)) {T' : ∀ j, IntSimplex (k j) m}
    (hT' : ∀ j, IsSeparated (T' j)) (h : (fun j => (T j).spatial f) = T') :
    (straighten hτ i hT σ).spatial f = straighten (hτ.comp_map f) i hT' (σ.spatial f) := by
  refine StrSimplex.ext_total
    (PBordSegal.spatial_straighten hτ i hT σ.toPBordSimplex f hT' h) fun q hq hq' => ?_
  subst h
  exact (hat_spatial σ f ⟨_, hq'.1.2⟩ q.2).symm

end Straighten

/-! ### The move to stairs -/

section Flatten

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (i : Fin d)
  (σ : StrSimplex F E r n d k l) (hσ : ∀ j, IsSeparated (σ.I j))

/-- The move to stairs does not fall. -/
theorem isSteady_flatten (σ : PBordSimplex r n d k l) (hσ : ∀ j, IsSeparated (σ.I j)) :
    IsSteady σ (isChange_of_isMove (fun j => isMove_flatten hτ (hσ j)) i) :=
  isSteady_of_deriv_nonneg fun q _ j => deriv_move_nonneg
    (fun c => hσ j _ _ c.castSucc_lt_succ q.2)
    (StrictMono.monotone fun c c' h =>
      dividingPoint_lt (σ.I j) (Nat.succ_lt_succ h) (by omega) h.le q.2)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _

/-- The move of a structured family with separated intervals to a family that does not change along
them. -/
def flatten : StrSimplex F E r n d k l :=
  strChange σ (isChange_of_isMove (fun j => isMove_flatten hτ (hσ j)) i)
    (isSteady_flatten hτ i σ.toPBordSimplex hσ)

/-- The move is natural in the parameters. -/
theorem spatial_flatten (f : Fin (m + 1) → Fin (l + 1)) : (flatten hτ i σ hσ).spatial f =
    flatten (hτ.comp_map f) i (σ.spatial f) fun j => (hσ j).spatial f :=
  StrSimplex.ext_total (PBordSegal.spatial_flatten hτ i σ.toPBordSimplex hσ f) fun q _ hq' =>
    (hat_spatial σ f ⟨_, hq'.1.2⟩ q.2).symm

/-- The move begins with the family itself. -/
theorem flatten_zero : flatten (ExtSimplex.isSmooth_const 0) i σ hσ = σ :=
  strChange_eq_self rfl fun j x s => by simp [Real.smoothTransition.zero]

/-- The move ends like the move to the intervals of the family. -/
theorem flatten_one : flatten (ExtSimplex.isSmooth_const 1) i σ hσ =
    straighten (ExtSimplex.isSmooth_const 1) i hσ σ :=
  StrSimplex.ext_total (PBordSegal.flatten_one i σ.toPBordSimplex hσ) fun q hq hq' =>
    hat_congr σ (x := ⟨_, hq.1.2⟩) (y := ⟨_, hq'.1.2⟩) (Prod.ext rfl (Prod.ext (funext fun j =>
      Eq.trans (by simp [changeMap, Real.smoothTransition.one])
        (height_one (σ.I j) (σ.I j) _ _).symm) rfl)) q.2

/-- The move keeps families that do not change along the interiors of their intervals. -/
theorem IsProduct.flatten (h : IsProduct i σ) : IsProduct i (flatten hτ i σ hσ) := by
  refine isProduct_strChange (h.1.flatten hτ i σ.toPBordSimplex hσ) fun c x y t hx ht hy => ?_
  have e : ∀ y ∈ Ioo ((σ.I i).a c x.1.2.2) ((σ.I i).b c x.1.2.2),
      (1 - Real.smoothTransition (τ x.1.2.2)) * y + Real.smoothTransition (τ x.1.2.2) *
        stairs ((σ.I i).a · x.1.2.2) ((σ.I i).b · x.1.2.2)
          (fun c => dividingPoint (σ.I i) (c + 1) (k i + 2) c x.1.2.2) y ∈
            Ioo ((σ.I i).a c x.1.2.2) ((σ.I i).b c x.1.2.2) := fun y hy => by
    rw [stairs_eq (fun c => ((σ.I i).lt c _).le) (fun c => hσ i _ _ c.castSucc_lt_succ _)
      (Ioo_subset_Icc_self hy)]
    exact convex_Ioo _ _ hy (dividingPoint_mem _ (by omega) (by omega) c _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _)
  refine h.2 c _ _ _ (e _ hx) (e t ht) ?_
  exact (congrArg _ hy).trans (changeTotal_update x.1 t)

end Flatten

/-! ### The inclusion of the families with fixed intervals -/

section Standard

variable (i : Fin d) (K : (Fin d → SimplexCategory)ᵒᵖ) (J : ∀ j, IntSimplex (K.unop j).len 0)
  (hJ : ∀ j, IsSeparated (J j))

/-- Every family of structured bordisms is moved to the fixed intervals `J`. -/
def toStandard : (PBordStrV F E r n d).obj K ⟶ (standard F E r n i K J : SSet.{0}) where
  app L := TypeCat.ofHom fun σ => ⟨straighten (ExtSimplex.isSmooth_const 1) i
    (fun j => (hJ j).spatial fun _ => 0) σ, funext fun j => moving_one _ _,
      isProduct_straighten_one i _ σ⟩
  naturality L L' f := by
    ext σ : 3
    exact Subtype.ext (spatial_straighten (ExtSimplex.isSmooth_const 1) i
      (fun j => (hJ j).spatial fun _ => 0) σ f.unop.toOrderHom
      (fun j => (hJ j).spatial fun _ => 0) (funext fun j => ((J j).spatial_comp _ _).symm)).symm

include hJ in
/-- **The families with fixed separated intervals** include into all families by a weak
equivalence. -/
theorem isWeakEquivalence_standard : IsWeakEquivalence (standard F E r n i K J).ι := by
  refine isWeakEquivalence_of_homotopyInverse _ (toStandard i K J hJ) ?_ ?_
  · have hσ : ∀ {L : SimplexCategoryᵒᵖ} (σ : (standard F E r n i K J : SSet.{0}).obj L) (j : Fin d),
        IsSeparated (σ.1.I j) := fun σ j => by
      rw [σ.2.1]
      exact (hJ j).spatial _
    refine (mk_eq_mk_of_smooth (A := standard F E r n i K J) (B := standard F E r n i K J)
      (fun {L} σ τ hτ => ⟨flatten hτ i σ.1 (hσ σ), σ.2.1, σ.2.2.flatten hτ i _ _⟩)
      (fun f σ τ hτ => Subtype.ext (spatial_flatten hτ i σ.1 (hσ σ) f.unop.toOrderHom))
      (fun σ => Subtype.ext (flatten_zero i σ.1 (hσ σ))) fun {L} σ => Subtype.ext ?_).symm
    exact (flatten_one i σ.1 (hσ σ)).trans (straighten_congr _ i _ σ.1
      (fun j => (hJ j).spatial fun _ => 0) σ.2.1)
  · exact (mk_eq_mk_of_smooth (A := (PBordStrV F E r n d).obj K) (B := (PBordStrV F E r n d).obj K)
      (fun {L} σ τ hτ => straighten hτ i (fun j => (hJ j).spatial fun _ => 0) σ)
      (fun f σ τ hτ => spatial_straighten hτ i _ σ f.unop.toOrderHom _
        (funext fun j => ((J j).spatial_comp _ _).symm))
      (fun σ => straighten_zero i _ σ) fun σ => rfl).symm

end Standard

end AdditionalLemmas.StrSegal
