import Canon.AlgebraicTopology.FactorizationHomology.RanSpace.Cosheaf
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite RanSpace

namespace HT.Witnesses.AlgebraicTopology.FactorizationHomology.RanSpace.Cosheaf

/-- The open `{t} ⊆ S⁰`. -/
def ptTrue : Opens Bool := ⟨{true}, isOpen_discrete _⟩

/-- The open `{f} ⊆ S⁰`. -/
def ptFalse : Opens Bool := ⟨{false}, isOpen_discrete _⟩

/-- The object `(Ran({t}), Ran({f}))` of `Fact(S⁰)^⊗`: `Ψ` of the pair of disks `({t}, {f})`. -/
def boolPairFactTensor : FactTensor Bool := psiObj ![ptTrue, ptFalse]

/-- The active map `⟨2⟩ → ⟨1⟩` of `Fin_*`. -/
def activeTwo : Option (Fin 2) → Option (Fin 1) := fun o => o.map fun _ => 0

/-- The active morphism `(Ran({t}), Ran({f})) → (Ran(S⁰))` of `Fact(S⁰)^⊗` (the binary operation
of the operad): `Ran({t})`, `Ran({f})` are independent and `Ran({t}) ⋆ Ran({f}) ⊆ Ran(S⁰)`. -/
def boolMulHom : FactTensor.Hom boolPairFactTensor (psiObj ![(⊤ : Opens Bool)]) :=
  psiHom ![ptTrue, ptFalse] ![⊤] activeTwo rfl
    (fun o => match o with
      | none => ⟨none, rfl⟩
      | some i => ⟨some 0, by rw [Subsingleton.elim i 0]; rfl⟩)
    (fun _ j k hjk _ _ => by
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · exact Set.disjoint_singleton.2 (by decide)
      · exact Set.disjoint_singleton.2 (by decide)
      · exact (hjk rfl).elim)
    (fun i _ _ _ _ => by fin_cases i; exact trivial)

/-- The transition maps of the truncation tower commute with the units. -/
theorem truncationUnit_comp (M : Type) [TopologicalSpace M] (n : ℕ)
    (F : (TopCat.of (RanSpace M)).Sheaf Type) :
    (truncationUnit M (n + 1)).app F ≫ (truncationMap M n).app F = (truncationUnit M n).app F := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((TopCat.Sheaf.pullbackPushforwardAdjunction Type (inclLE M (n + 1))).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction Type (inclSucc M n)))
    (TopCat.Sheaf.pullbackPushforwardAdjunction Type (inclLE M n)) F
  rw [Adjunction.comp_unit_app, Category.assoc] at h
  exact h

/-- Condition (1) of constructibility holds when the units `F → i(n)_* i(n)^* F` are
invertible for all large `n`. -/
theorem cond1_of_isIso (M : Type) [TopologicalSpace M] (F : (TopCat.of (RanSpace M)).Sheaf Type)
    (N : ℕ) (hN : ∀ n, N ≤ n → IsIso ((truncationUnit M n).app F))
    (G : (TopCat.of (RanSpace M)).Sheaf Type) (g : ∀ n, G ⟶ (truncation M n).obj F)
    (hg : ∀ n, g (n + 1) ≫ (truncationMap M n).app F = g n) :
    ∃! f : G ⟶ F, ∀ n, f ≫ (truncationUnit M n).app F = g n := by
  have hτ : ∀ n, N ≤ n → IsIso ((truncationMap M n).app F) := fun n hn => by
    have := hN n hn
    have := hN (n + 1) (by omega)
    have e : (truncationMap M n).app F =
        inv ((truncationUnit M (n + 1)).app F) ≫ (truncationUnit M n).app F := by
      rw [IsIso.eq_inv_comp, truncationUnit_comp]
    rw [e]
    infer_instance
  have := hN N le_rfl
  refine ⟨g N ≫ inv ((truncationUnit M N).app F), fun n => ?_, fun f hf => ?_⟩
  · set f := g N ≫ inv ((truncationUnit M N).app F)
    have down : ∀ n, f ≫ (truncationUnit M (n + 1)).app F = g (n + 1) →
        f ≫ (truncationUnit M n).app F = g n := fun n h => by
      rw [← truncationUnit_comp, ← Category.assoc, h, hg]
    have up : ∀ n, N ≤ n → f ≫ (truncationUnit M n).app F = g n →
        f ≫ (truncationUnit M (n + 1)).app F = g (n + 1) := fun n hn h => by
      have := hτ n hn
      rw [← cancel_mono ((truncationMap M n).app F), Category.assoc, truncationUnit_comp, h, hg]
    have base : f ≫ (truncationUnit M N).app F = g N := by simp [f]
    have hle : ∀ k n, n + k = N → f ≫ (truncationUnit M n).app F = g n := by
      intro k
      induction k with
      | zero => intro n h; subst h; exact base
      | succ k ih => intro n h; exact down n (ih (n + 1) (by omega))
    have hge : ∀ k, f ≫ (truncationUnit M (N + k)).app F = g (N + k) := by
      intro k
      induction k with
      | zero => exact base
      | succ k ih => exact up (N + k) (by omega) ih
    rcases le_total n N with h | h
    · exact hle (N - n) n (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hge k
  · rw [← hf N, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Every sheaf of sets on a discrete space is locally constant. -/
theorem isLocallyConstantOfSets_of_discrete {X : TopCat.{0}} [DiscreteTopology X]
    (F : X.Sheaf Type) : F.IsLocallyConstantOfSets := fun x => by
  let U : Opens X := ⟨{x}, isOpen_discrete _⟩
  have hU : ∀ W : Opens X, x ∈ W → U ≤ W := fun W hW y hy => by
    obtain rfl : y = x := hy
    exact hW
  have key : ∀ (W : Opens X) (hW : x ∈ W) (i : W ⟶ U) (s : F.presheaf.obj (op U)),
      F.presheaf.map (homOfLE (hU W hW)).op (F.presheaf.map i.op s) = s := by
    intro W hW i s
    rw [← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (homOfLE (hU W hW) ≫ i) (𝟙 U), op_id, Functor.map_id_apply]
  refine ⟨U, Set.mem_singleton x, F.presheaf.obj (op U), id, fun y hy => ?_⟩
  have hyx : y = x := hy
  refine ⟨fun s t hst => ?_, fun g => ?_⟩
  · obtain ⟨W, hW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq F.presheaf y hy hy s t hst
    have hxW : x ∈ W := hyx ▸ hW
    rw [← key W hxW iU s, ← key W hxW iU t, e, Subsingleton.elim iV iU]
  · obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf g
    exact ⟨F.presheaf.map (homOfLE (hU V (hyx ▸ hV))).op s,
      TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩

/-- For discrete `M`, `Ran(M)` is discrete. -/
theorem ranSpace_discrete (M : Type) [TopologicalSpace M] [DiscreteTopology M] :
    DiscreteTopology (RanSpace M) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun S => ?_
  have : Finite S.1 := S.2.1.to_subtype
  have : Nonempty S.1 := S.2.2.to_subtype
  obtain ⟨k, hk⟩ : ∃ k, Nat.card S.1 = k + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (k + 1) ≃ S.1 := ((Finite.equivFin S.1).trans (finCongr hk)).symm
  refine isOpen_generateFrom_of_mem ⟨k, fun i => {(e i : M)}, fun _ => isOpen_discrete _,
    fun i j h => Set.disjoint_singleton.2 fun h' => h (e.injective (Subtype.ext h')), ?_⟩
  ext T
  simp only [Set.mem_singleton_iff, basicSet, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    refine ⟨fun x hx => Set.mem_iUnion.2 ⟨e.symm ⟨x, hx⟩, by simp⟩, fun i => ⟨e i, (e i).2, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine Subtype.ext (Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (h1 hx)
      rw [Set.mem_singleton_iff.1 hi]; exact (e i).2
    · obtain ⟨y, hy, hy'⟩ := h2 (e.symm ⟨x, hx⟩)
      rw [Set.mem_singleton_iff.1 hy', Equiv.apply_symm_apply] at hy
      exact hy
section

variable {X Y : TopCat.{0}} (f : X ⟶ Y) [IsIso f]

/-- Presheaf pushforward along a homeomorphism is an equivalence. -/
instance presheafPushforward_isEquivalence : (TopCat.Presheaf.pushforward (Type) f).IsEquivalence :=
  (TopCat.Presheaf.presheafEquivOfIso (Type) (asIso f)).isEquivalence_functor

/-- Sheaf pushforward along a homeomorphism is faithful. -/
instance sheafPushforward_faithful : (TopCat.Sheaf.pushforward (Type) f).Faithful :=
  Functor.Faithful.of_comp_iso (G := TopCat.Sheaf.forget (Type) Y)
    (H := TopCat.Sheaf.forget (Type) X ⋙ TopCat.Presheaf.pushforward (Type) f) (Iso.refl _)

/-- Sheaf pushforward along a homeomorphism is full. -/
instance sheafPushforward_full : (TopCat.Sheaf.pushforward (Type) f).Full :=
  Functor.Full.of_comp_faithful_iso (G := TopCat.Sheaf.forget (Type) Y)
    (H := TopCat.Sheaf.forget (Type) X ⋙ TopCat.Presheaf.pushforward (Type) f) (Iso.refl _)

/-- Sheaf pushforward along a homeomorphism is essentially surjective. -/
instance sheafPushforward_essSurj : (TopCat.Sheaf.pushforward (Type) f).EssSurj where
  mem_essImage F := ⟨(TopCat.Sheaf.pushforward (Type) (inv f)).obj F,
    ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso
      ((TopCat.Presheaf.presheafEquivOfIso (Type) (asIso f)).counitIso.app F.obj)⟩⟩

/-- Along a homeomorphism the unit `F → f_* f^* F` is invertible. -/
theorem unit_isIso (F : Y.Sheaf (Type)) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type) f).unit.app F) := by
  have : (TopCat.Sheaf.pushforward (Type) f).IsEquivalence := {}
  have : (TopCat.Sheaf.pullback (Type) f).IsEquivalence :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (Type) f).isEquivalence_left_of_isEquivalence_right
  infer_instance
end

/-- The étalé functor `U ↦ {p // π p ∈ U}`. -/
def etale {X : TopCat.{0}} {P : Type} (π : P → X) : Opens X ⥤ Type where
  obj U := {p // π p ∈ U}
  map i := ↾fun p => ⟨p.1, i.le p.2⟩

/-- `U ↦ {p // π p ∈ U}` is a cosheaf: `Hom(-, c)` is the sheaf of all functions. -/
theorem etale_isCosheaf {X : TopCat.{0}} {P : Type} (π : P → X) : IsCosheaf (etale π) := by
  intro c
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι U sf hsf
  let t : ∀ i, (etale π).obj (U i) ⟶ c := sf
  have ht : ∀ i j (p : P) (hi : π p ∈ U i) (hj : π p ∈ U j), t i ⟨p, hi⟩ = t j ⟨p, hj⟩ :=
    fun i j p hi hj => ConcreteCategory.congr_hom (hsf i j)
      (⟨p, (⟨hi, hj⟩ : π p ∈ U i ⊓ U j)⟩ : (etale π).obj (U i ⊓ U j))
  have hmem : ∀ p : (etale π).obj (iSup U), ∃ i, π p.1 ∈ U i := fun p =>
    Opens.mem_iSup.1 p.2
  refine ⟨(↾fun p => t (hmem p).choose ⟨p.1, (hmem p).choose_spec⟩ :
    (etale π).obj (iSup U) ⟶ c), ?_, ?_⟩
  · intro i
    refine ConcreteCategory.hom_ext (C := Type) (X := (etale π).obj (U i)) _ (t i) fun p => ?_
    exact ht _ _ _ _ _
  · intro s hs
    refine ConcreteCategory.hom_ext (C := Type) (X := (etale π).obj (iSup U)) s _ fun p => ?_
    exact ConcreteCategory.congr_hom (hs (hmem p).choose)
      (⟨p.1, (hmem p).choose_spec⟩ : (etale π).obj _)

/-- Decorated points of `Ran(M)`: `(S, a)` with `a : M → Bool` vanishing off `S`. -/
def Decorated (M : Type) : Type := {q : RanSpace M × (M → Bool) // ∀ x ∉ q.1.1, q.2 x = false}

/-- `(S, a) · (T, b) = (S ∪ T, a ⊔ b)`. -/
def decMul {M : Type} (p q : Decorated M) : Decorated M :=
  ⟨(union p.1.1 q.1.1, p.1.2 ⊔ q.1.2), fun x hx => by
    have hx' : x ∉ p.1.1.1 ∧ x ∉ q.1.1.1 := by simpa [union, not_or] using hx
    simp [p.2 x hx'.1, q.2 x hx'.2]⟩

/-- `decMul` is commutative. -/
theorem decMul_comm {M : Type} (p q : Decorated M) : decMul p q = decMul q p :=
  Subtype.ext (Prod.ext (Subtype.ext (Set.union_comm _ _)) (sup_comm _ _))

/-- `decMul` is associative. -/
theorem decMul_assoc {M : Type} (p q r : Decorated M) :
    decMul (decMul p q) r = decMul p (decMul q r) :=
  Subtype.ext (Prod.ext (Subtype.ext (Set.union_assoc _ _ _)) (sup_assoc _ _ _))

/-- For independent `U ∋ S`, `V ∋ T`, `(S, a)` is recovered from `(S ∪ T, a ⊔ b)`. -/
theorem decMul_left {M : Type} {U V : Set (RanSpace M)} (hUV : Independent U V)
    {p q : Decorated M} (hp : p.1.1 ∈ U) (hq : q.1.1 ∈ V) (x : M) :
    (x ∈ p.1.1.1 ↔ x ∈ (decMul p q).1.1.1 ∧ x ∈ support U) ∧
      (x ∈ support U → p.1.2 x = (decMul p q).1.2 x) ∧ (x ∉ support U → p.1.2 x = false) := by
  have hpU : ∀ y ∈ p.1.1.1, y ∈ support U := fun y hy => Set.mem_biUnion hp hy
  have hqV : ∀ y ∈ q.1.1.1, y ∈ support V := fun y hy => Set.mem_biUnion hq hy
  refine ⟨⟨fun h => ⟨Or.inl h, hpU x h⟩, fun ⟨h, hU⟩ => h.resolve_right fun hq' =>
    Set.disjoint_left.1 hUV hU (hqV x hq')⟩, fun hU => ?_, fun hU => p.2 x fun h => hU (hpU x h)⟩
  have : q.1.2 x = false := q.2 x fun hq' => Set.disjoint_left.1 hUV hU (hqV x hq')
  simp [decMul, this]

/-- The left factor of `decMul` is determined, for independent `U`, `V`. -/
theorem decMul_inj {M : Type} {U V : Set (RanSpace M)} (hUV : Independent U V)
    {p q p' q' : Decorated M} (hp : p.1.1 ∈ U) (hq : q.1.1 ∈ V) (hp' : p'.1.1 ∈ U)
    (hq' : q'.1.1 ∈ V) (h : decMul p q = decMul p' q') : p = p' := by
  refine Subtype.ext (Prod.ext (Subtype.ext (Set.ext fun x => ?_)) (funext fun x => ?_))
  · rw [(decMul_left hUV hp hq x).1, (decMul_left hUV hp' hq' x).1, h]
  · by_cases hU : x ∈ support U
    · rw [(decMul_left hUV hp hq x).2.1 hU, (decMul_left hUV hp' hq' x).2.1 hU, h]
    · rw [(decMul_left hUV hp hq x).2.2 hU, (decMul_left hUV hp' hq' x).2.2 hU]

/-- The functor `U ↦ {(S, a) : S ∈ U}` on `Opens (Ran(M))`. -/
def decoratedFunctor (M : Type) [TopologicalSpace M] : Opens (RanSpace M) ⥤ Type :=
  etale (X := TopCat.of (RanSpace M)) (fun q : Decorated M => q.1.1)

/-- The values of `decoratedFunctor`. -/
theorem decoratedFunctor_obj (M : Type) [TopologicalSpace M] (U : Opens (RanSpace M)) :
    (decoratedFunctor M).obj U = {p : Decorated M // p.1.1 ∈ U} := rfl

/-- The structure map `F U ⊗ F V → F W`, `((S, a), (T, b)) ↦ (S ∪ T, a ⊔ b)`. -/
def decoratedMul (M : Type) [TopologicalSpace M] (U V W : Opens (RanSpace M))
    (s : starProd (U : Set (RanSpace M)) V ⊆ W) :
    (decoratedFunctor M).obj U ⊗ (decoratedFunctor M).obj V ⟶ (decoratedFunctor M).obj W :=
  ↾fun pq => ⟨decMul pq.1.1 pq.2.1, s ⟨_, pq.1.2, _, pq.2.2, rfl⟩⟩

/-- `Ran(S⁰) = Ran_{≤ n}(S⁰)` for `n ≥ 2`, so `i(n)` is a homeomorphism. -/
theorem inclLE_bool_isIso (n : ℕ) (hn : 2 ≤ n) : IsIso (inclLE Bool n) := by
  have := ranSpace_discrete Bool
  refine TopCat.isIso_of_bijective_of_isOpenMap _ ⟨Subtype.val_injective, fun S => ?_⟩
    fun _ _ => isOpen_discrete _
  refine ⟨⟨S, ?_⟩, rfl⟩
  have := Set.ncard_le_card S.1
  simp only [Nat.card_eq_fintype_card, Fintype.card_bool] at this
  exact this.trans hn

/-- Every sheaf of sets on `Ran(S⁰)` is constructible. -/
theorem bool_isConstructible (F : (TopCat.of (RanSpace Bool)).Sheaf Type) :
    IsConstructible Bool F := by
  have := ranSpace_discrete Bool
  refine ⟨fun G g hg => cond1_of_isIso Bool F 2 (fun n hn => ?_) G g hg, fun n => ?_⟩
  · have := inclLE_bool_isIso n hn
    exact unit_isIso (inclLE Bool n) F
  · exact isLocallyConstantOfSets_of_discrete _

/-- The factorizable cosheaf on `Ran(S⁰)`, `S⁰ = Bool` the two-point 0-manifold, of the nonunital
`E_{S⁰}`-algebra of sets with value `Bool` at each point: `F(U) = ⊔_{S ∈ U} Bool^S`, with structure
maps `((S, a), (T, b)) ↦ (S ∪ T, a ⊔ b)`. -/
def boolFactorizableCosheaf : FactorizableCosheaf Bool Type where
  toFunctor := decoratedFunctor Bool
  isConstructibleCosheaf := ⟨etale_isCosheaf _, fun _ => bool_isConstructible _⟩
  mul U V W _ s := decoratedMul Bool U V W s
  mul_natural _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  mul_comm _ _ _ _ _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (decMul_comm _ _)
  mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (decMul_assoc _ _ _).symm
  isIso_mul U V h hUV := by
    refine (isIso_iff_bijective _).2 ⟨fun pq pq' e => ?_, fun r => ?_⟩
    · have e' : decMul pq.1.1 pq.2.1 = decMul pq'.1.1 pq'.2.1 := congrArg Subtype.val e
      have h1 := decMul_inj h pq.1.2 pq.2.2 pq'.1.2 pq'.2.2 e'
      rw [decMul_comm pq.1.1, decMul_comm pq'.1.1] at e'
      have h2 := decMul_inj (Disjoint.symm h) pq.2.2 pq.1.2 pq'.2.2 pq'.1.2 e'
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · classical
      obtain ⟨S, hS, T, hT, hST⟩ := r.2
      let a : Decorated Bool :=
        ⟨(S, fun x => if x ∈ S.1 then r.1.1.2 x else false), fun x hx => by simp [hx]⟩
      let b : Decorated Bool :=
        ⟨(T, fun x => if x ∈ T.1 then r.1.1.2 x else false), fun x hx => by simp [hx]⟩
      refine ⟨(⟨a, hS⟩, ⟨b, hT⟩), Subtype.ext (Subtype.ext (Prod.ext hST (funext fun x => ?_)))⟩
      change ((if x ∈ S.1 then r.1.1.2 x else false) || if x ∈ T.1 then r.1.1.2 x else false) =
        r.1.1.2 x
      have hr := r.1.2 x
      have hST' : S.1 ∪ T.1 = r.1.1.1.1 := congrArg Subtype.val hST
      by_cases h1 : x ∈ S.1
      · simp [h1]
      by_cases h2 : x ∈ T.1
      · simp [h1, h2]
      simp only [h1, h2, if_false, Bool.or_false]
      exact (hr (by rw [← hST']; simp [h1, h2])).symm

end HT.Witnesses.AlgebraicTopology.FactorizationHomology.RanSpace.Cosheaf
