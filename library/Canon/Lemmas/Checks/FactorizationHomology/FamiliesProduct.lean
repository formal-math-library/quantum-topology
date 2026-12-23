/-
Families of objects as relative products of their members.
-/
import Canon.Lemmas.Checks.FactorizationHomology.InertLifts
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.CommutativeModules.ForgetOperadMap
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalFiller
import Canon.Lemmas.InfinityCat.RightFibrationSpheres

/-!
# Families of objects as relative products of their members

Let `f : E ⟶ snglrNerve` be a right fibration.  The markings of a simplex of families whose last
edge keeps one member only are those of its last face that end at this member.  So objects of `E`
for the members of a horn at the last vertex extend to the simplex, one marking at a time.  Hence a
family of objects is the product of its members relative to pointed finite sets, as a family of
singular manifolds is.

## Main results

* `BManifold.isRelativeProduct_familyProj`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Topology.SnglrFam SimplicialCategory

noncomputable section

namespace Topology.SnglrFam

/-- The index maps of a restricted simplex are those of the simplex. -/
theorem indexMap_map {d k : SimplexCategoryᵒᵖ} (σ : snglrTensorNerve.obj d) (θ : d ⟶ k)
    {a b : Fin (k.unop.len + 1)} (hab : a ≤ b) :
    indexMap (snglrTensorNerve.map θ σ) (a := ⟨a⟩) (b := ⟨b⟩) hab =
      indexMap σ (a := ⟨θ.unop.toOrderHom a⟩) (b := ⟨θ.unop.toOrderHom b⟩)
        (ULift.up_le.2 (θ.unop.toOrderHom.monotone hab)) :=
  let w := CoherentNerve.Chains.edge (J := ULift.{0} (Fin (k.unop.len + 1))) ⟨a⟩ ⟨b⟩ hab (op ⦋0⦌)
  (index_eq_indexMap (σ := snglrTensorNerve.map θ σ) hab _ w).symm.trans
    (index_eq_indexMap (σ := σ) (a := ⟨θ.unop.toOrderHom a⟩) (b := ⟨θ.unop.toOrderHom b⟩)
      (ULift.up_le.2 (θ.unop.toOrderHom.monotone hab)) _
      (CoherentNerve.Chains.push θ.unop.toOrderHom.uliftMap w))

/-- An edge over `ρ^i` keeps the member of index `i` only. -/
theorem indexMap_ne_none_iff {s : snglrTensorNerve _⦋1⦌} {n : ℕ} {i : Fin n}
    (h : snglrTensorNerve.proj.app _ s = (NFin.rho.{1} n i).edge) (j) :
    indexMap s (a := ⟨0⟩) (b := ⟨1⟩) (Fin.zero_le _) j ≠ none ↔ j.val = i.val := by
  have hρ : ∀ j : Fin n, FinPtd.rho.{1} n i j ≠ none ↔ j.val = i.val := fun j => by
    by_cases hj : j = i
    · exact iff_of_true (by simp [FinPtd.rho, hj]) (congrArg Fin.val hj)
    · exact iff_of_false (by simp [FinPtd.rho, hj]) fun h => hj (Fin.ext h)
  have key : ∀ F : ComposableArrows FinPtd.{1} 1, F = (NFin.rho.{1} n i).edge →
      ∀ j, F.map (homOfLE (Fin.zero_le (1 : Fin 2))) j ≠ none ↔ j.val = i.val := by
    rintro _ rfl j
    exact hρ j
  exact key _ h j

/-- Keeping the member of an index only, read at equal vertices. -/
theorem indexMap_ne_none_congr {n m : ℕ} {σ : snglrTensorNerve _⦋n⦌}
    {a a' b b' : ULift.{0} (Fin (n + 1))} (ha : a = a') (hb : b = b') (h : a ≤ b) (h' : a' ≤ b')
    (H : ∀ j, indexMap σ h j ≠ none ↔ j.val = m) (j) :
    indexMap σ h' j ≠ none ↔ j.val = m := by
  subst ha hb
  exact H j

/-- A marking of a face at the first vertex that lives up to the last vertex is the restriction of
one marking of the simplex only. -/
theorem existsUnique_thread_of_live {n : ℕ} {σ : snglrTensorNerve _⦋n⦌} {k : SimplexCategoryᵒᵖ}
    (θ : op ⦋n⦌ ⟶ k) (h0 : θ.unop.toOrderHom 0 = 0)
    {p : ∀ a, Fin ((snglrTensorNerve.map θ σ).obj ⟨a⟩).card}
    (hp : IsThread (σ := snglrTensorNerve.map θ σ) p)
    (hlive : indexMap σ (a := ⟨θ.unop.toOrderHom 0⟩) (b := ⟨Fin.last _⟩) (Fin.le_last _)
      (p (ULift.up 0)) ≠ none) :
    ∃! T : snglrMarkedNerve _⦋n⦌,
      snglrMarkedNerve.forget.app _ T = σ ∧ snglrMarkedNerve.map θ T = markThread p hp := by
  have h : ∀ {a : ULift.{0} (Fin (n + 1))} (_ : a = ⟨0⟩) (ha : a ≤ ⟨Fin.last _⟩)
      (q : Fin (σ.obj ⟨a⟩).card), indexMap σ ha q ≠ none → ∃ o, IsThread (σ := σ) o ∧ o a = q := by
    rintro a rfl ha q hq
    exact exists_thread_of_last q hq
  obtain ⟨o, ho, ho0⟩ := h (congrArg ULift.up h0) _ _ hlive
  refine ⟨markThread o ho, ⟨forget_markThread o ho, marked_ext (fun v => ?_) ?_⟩, ?_⟩
  · refine congrArg (Sigma.mk _) (Option.some_injective _ ?_)
    refine ((ho (ULift.up_le.2 (θ.unop.toOrderHom.monotone (Fin.zero_le v.as.down)))).symm.trans
      ?_).trans (indexMap_of_isThread_map θ hp (Fin.zero_le v.as.down))
    exact congrArg _ ho0
  · rw [NatTrans.naturality_apply snglrMarkedNerve.forget θ, forget_markThread, forget_markThread]
  · rintro T ⟨hT, hTS⟩
    obtain ⟨o', ho', rfl⟩ := exists_eq_markThread T hT
    have e : o' ⟨θ.unop.toOrderHom 0⟩ = o ⟨θ.unop.toOrderHom 0⟩ :=
      (eq_of_heq (Sigma.mk.inj (congrArg
        (fun U : snglrMarkedNerve.obj k => U.obj ⟨⟨0⟩⟩) hTS)).2).trans ho0.symm
    obtain rfl : o' = o := funext fun a =>
      ho'.eq ho (le_of_eq_of_le (congrArg ULift.up h0) (Fin.zero_le a.down)) e
    rfl

end Topology.SnglrFam

namespace BManifold

open SegalFiller

/-- The horn at the last vertex, in the boundary. -/
def hornToBoundary (k : ℕ) : (lastHorn k : SSet.{1}) ⟶ ∂Δ[k + 2] :=
  Subcomplex.homOfLE fun _ _ => lastHorn_le_boundary

/-- The face opposite to the last vertex, in the boundary. -/
abbrev faceToBoundary (k : ℕ) : Δ[k + 1] ⟶ (∂Δ[k + 2] : SSet.{1}) :=
  boundary.ι (Fin.last (k + 2))

/-- Maps on the horn at the last vertex and on the face opposite to it glue. -/
theorem exists_glue_boundary {X : SSet.{1}} {k : ℕ} (l : (lastHorn k : SSet.{1}) ⟶ X)
    (L : Δ[k + 1] ⟶ X) (h : faceToHorn k ≫ l = ∂Δ[k + 1].ι ≫ L) :
    ∃ g : (∂Δ[k + 2] : SSet.{1}) ⟶ X, hornToBoundary k ≫ g = l ∧ faceToBoundary k ≫ g = L := by
  let z : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  obtain ⟨g, hg, hg'⟩ := exists_glue (Z := Δ[0]) (snd _ _ ≫ l) (snd _ _ ≫ L) (by
    rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, h])
  exact ⟨lift (SSet.const z) (𝟙 _) ≫ g, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y =>
    hg d _ y _, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => hg' d _ y _⟩

/-- Maps on the boundary agree if they agree on the horn and on the face. -/
theorem boundary_hom_ext {X : SSet.{1}} {k : ℕ} {g g' : (∂Δ[k + 2] : SSet.{1}) ⟶ X}
    (h : hornToBoundary k ≫ g = hornToBoundary k ≫ g')
    (h' : faceToBoundary k ≫ g = faceToBoundary k ≫ g') : g = g' := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ => ?_
  rcases mem_lastHorn_or_exists hz with hz' | ⟨y, rfl⟩
  · exact ConcreteCategory.congr_hom (congr_app h d) ⟨z, hz'⟩
  · exact ConcreteCategory.congr_hom (congr_app h' d) y

variable {E : SSet.{1}} {f : E ⟶ snglrNerve}

/-- A marked member outside the boundary of a simplex lies on one marking only. -/
theorem existsUnique_marking_of_boundary {n : ℕ} {τ : Δ[n] ⟶ snglrTensorNerve}
    {d : SimplexCategoryᵒᵖ} (w : (markedOver snglrMarkedNerve.forget τ : SSet.{1}).obj d)
    (hw : w.1.1 ∉ (∂Δ[n] : (Δ[n] : SSet.{1}).Subcomplex).obj d) :
    ∃! T : {T : snglrMarkedNerve _⦋n⦌ // snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv τ},
      (SSet.yonedaEquiv.symm T.1 : Δ[n] ⟶ _).app d w.1.1 = w.1.2 := by
  let θ := (stdSimplex.objEquiv w.1.1).op
  have hhit : ∀ l, ∃ v, θ.unop.toOrderHom v = l := fun l => by
    by_contra hne
    exact hw ((mem_boundary_iff_notMem_range _).2 ⟨l, hne⟩)
  have h0 : θ.unop.toOrderHom 0 = 0 := by
    obtain ⟨v, hv⟩ := hhit 0
    exact le_antisymm (hv ▸ θ.unop.toOrderHom.monotone (Fin.zero_le v)) (Fin.zero_le _)
  obtain ⟨T, ⟨hT, hT'⟩, hu⟩ := existsUnique_thread_of_first (σ := SSet.yonedaEquiv τ) θ h0
    (hhit (Fin.last _)) (fun _ h => h) w.1.2 (w.2.trans (app_eq_map_yonedaEquiv τ w.1.1))
  exact ⟨⟨T, hT⟩, hT', fun T' hT'' => Subtype.ext (hu T'.1 ⟨T'.2, hT''⟩)⟩

variable {n k : ℕ} {σS : Fin n → (Δ[k + 2] ⟶ snglrTensorNerve)} {ωS : Δ[k + 1] ⟶ snglrTensorNerve}

/-- The face opposite to the last vertex, as an operator. -/
abbrev lastOp (k : ℕ) : op ⦋k + 2⦌ ⟶ op ⦋k + 1⦌ :=
  (SimplexCategory.δ (Fin.last (k + 2))).op

/-- The markings of some simplices of families. -/
abbrev Markings (σS : Fin n → (Δ[k + 2] ⟶ snglrTensorNerve)) : Type 1 :=
  Σ i, {T : snglrMarkedNerve _⦋k + 2⦌ //
    snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv (σS i)}

/-- The last edge of each simplex keeps the member of its index only. -/
def KeepIndex (σS : Fin n → (Δ[k + 2] ⟶ snglrTensorNerve)) : Prop :=
  ∀ i j, indexMap (SSet.yonedaEquiv (σS i)) (a := ⟨(lastOp k).unop.toOrderHom (Fin.last (k + 1))⟩)
    (b := ⟨Fin.last (k + 2)⟩) (Fin.le_last _) j ≠ none ↔ j.val = i.val

/-- The face opposite to the last vertex has the same first vertex. -/
theorem lastOp_zero : (lastOp k).unop.toOrderHom 0 = 0 :=
  Fin.succAbove_last_apply (n := k + 2) 0

/-- Markings of the simplices that agree on the last face are the same. -/
theorem KeepIndex.eq_of_map_eq (hS : KeepIndex σS) {a b : Markings σS}
    (h : snglrMarkedNerve.map (lastOp k) a.2.1 = snglrMarkedNerve.map (lastOp k) b.2.1) :
    a = b := by
  obtain ⟨i, T, hT⟩ := a
  obtain ⟨i', T', hT'⟩ := b
  obtain ⟨o, ho, rfl⟩ := exists_eq_markThread T hT
  obtain ⟨o', ho', rfl⟩ := exists_eq_markThread T' hT'
  have hi : ∀ {i : Fin n} {o : ∀ a, Fin (EnrichedFunctor.obj (SSet.yonedaEquiv (σS i)) ⟨a⟩).card},
      IsThread (σ := SSet.yonedaEquiv (σS i)) o →
        (o ⟨(lastOp k).unop.toOrderHom (Fin.last (k + 1))⟩).val = i.val := fun {i o} ho =>
    (hS i _).1 (by
      rw [ho (a := ⟨(lastOp k).unop.toOrderHom (Fin.last (k + 1))⟩) (b := ⟨Fin.last (k + 2)⟩)
        (Fin.le_last _)]
      exact Option.some_ne_none _)
  have hv : ∀ v : Fin (k + 2), (o ⟨(lastOp k).unop.toOrderHom v⟩).val =
      (o' ⟨(lastOp k).unop.toOrderHom v⟩).val := fun v =>
    congrArg (fun U : snglrMarkedNerve _⦋k + 1⦌ => (U.obj ⟨⟨v⟩⟩).idx.val) h
  obtain rfl : i = i' := Fin.ext ((hi ho).symm.trans ((hv _).trans (hi ho')))
  obtain rfl : o = o' := funext fun a =>
    ho.eq ho' (le_of_eq_of_le (congrArg ULift.up lastOp_zero) (Fin.zero_le a.down)) (Fin.ext (hv 0))
  rfl

/-- A marking of the common last face extends to one of the simplices. -/
theorem KeepIndex.exists_map_eq (hS : KeepIndex σS) (hω : ∀ i, lastFace k ≫ σS i = ωS)
    (hcard : (EnrichedFunctor.obj (SSet.yonedaEquiv ωS) ⟨⟨Fin.last (k + 1)⟩⟩).card = n)
    (T : {T : snglrMarkedNerve _⦋k + 1⦌ //
      snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv ωS}) :
    ∃ a : Markings σS, snglrMarkedNerve.map (lastOp k) a.2.1 = T.1 := by
  obtain ⟨T, hT⟩ := T
  let i : Fin n := ⟨(T.obj ⟨⟨Fin.last (k + 1)⟩⟩).idx.val, by
    refine (T.obj ⟨⟨Fin.last (k + 1)⟩⟩).idx.isLt.trans_eq (Eq.trans ?_ hcard)
    exact congrArg (fun U : snglrTensorNerve _⦋k + 1⦌ =>
      (EnrichedFunctor.obj U ⟨⟨Fin.last (k + 1)⟩⟩).card) hT⟩
  have hT' : snglrMarkedNerve.forget.app _ T =
      snglrTensorNerve.map (lastOp k) (SSet.yonedaEquiv (σS i)) :=
    hT.trans ((congrArg SSet.yonedaEquiv (hω i)).symm.trans (stdSimplex.yonedaEquiv_δ_comp _ _))
  obtain ⟨p, hp, h⟩ := exists_eq_markThread T hT'
  have hlive := (indexMap_trans (σ := SSet.yonedaEquiv (σS i))
    (a := ⟨(lastOp k).unop.toOrderHom 0⟩) (b := ⟨(lastOp k).unop.toOrderHom (Fin.last (k + 1))⟩)
    (c := ⟨Fin.last (k + 2)⟩)
    (ULift.up_le.2 ((lastOp k).unop.toOrderHom.monotone (Fin.zero_le _))) (Fin.le_last _)
    (p (ULift.up 0))).trans (congrArg (fun o => Option.bind o _)
      (indexMap_of_isThread_map (lastOp k) hp (Fin.zero_le (Fin.last (k + 1)))))
  obtain ⟨U, ⟨hU, hU'⟩, -⟩ := existsUnique_thread_of_live (lastOp k) lastOp_zero hp
    (ne_of_eq_of_ne hlive ((hS i _).2 (congrArg (fun U : snglrMarkedNerve _⦋k + 1⦌ =>
      (U.obj ⟨⟨Fin.last (k + 1)⟩⟩).idx.val) h)))
  exact ⟨⟨i, U, hU⟩, hU'.trans h⟩

/-- The members of a family are its product relative to pointed finite sets, when the families of
singular manifolds have this property and the objects lie over these by a right fibration. -/
theorem isRelativeProduct_familyProj (hf : IsRightFibration f)
    {x : (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋0⦌}
    {e : Fin n → (alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f) _⦋1⦌}
    (hx : (familyProj f).app _ x = NFin.pt n)
    (he : ∀ i, (familyProj f).app _ (e i) = (NFin.rho n i).edge)
    (hr : IsRelativeProduct snglrTensorNerve.proj (Members.base x) fun i => Members.base (e i)) :
    IsRelativeProduct (familyProj f) x e := by
  intro k ω₀ σ τ₀ τ hx₀ hσe hσω hτ₀ hτσ hττ
  let q := alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f
  obtain ⟨ωS, hωS₀, hωSτ, hS⟩ := hr k (ω₀ ≫ q) (fun i => σ i ≫ q) τ₀ τ
    (fun v hv => congrArg Members.base (hx₀ v hv)) (fun i => congrArg Members.base (hσe i))
    (fun i m s t h => congrArg Members.base (hσω i m s t h)) hτ₀ hτσ hττ
  choose σS hσS hσSτ hσSω using hS
  have hcard : (EnrichedFunctor.obj (SSet.yonedaEquiv ωS) ⟨⟨Fin.last (k + 1)⟩⟩).card = n := by
    have h : ωS.app _ (boundaryVertex k (Fin.last (k + 1))).1 = Members.base x :=
      (ConcreteCategory.congr_hom (congr_app hωS₀ _) (boundaryVertex k (Fin.last (k + 1)))).trans
        (congrArg Members.base (hx₀ _ rfl))
    exact (congrArg (fun U : snglrTensorNerve _⦋0⦌ => (EnrichedFunctor.obj U ⟨⟨0⟩⟩).card)
      ((app_eq_map_yonedaEquiv ωS _).symm.trans h)).trans
        (congrArg (fun F : ComposableArrows FinPtd.{1} 0 => (F.obj 0).card) hx)
  have hkeep : KeepIndex σS := fun i => by
    let φ : op ⦋k + 2⦌ ⟶ op ⦋1⦌ := (stdSimplex.objEquiv (lastEdge.{1} k).1).op
    have h₀ : (σS i).app _ (lastEdge k).1 = Members.base (e i) :=
      (ConcreteCategory.congr_hom (congr_app (hσS i) (op ⦋1⦌)) (lastEdge k)).trans
        (congrArg Members.base (hσe i))
    have h₁ : Members.base (e i) = snglrTensorNerve.map φ (SSet.yonedaEquiv (σS i)) :=
      h₀.symm.trans (app_eq_map_yonedaEquiv (σS i) _)
    have h₂ := indexMap_map (SSet.yonedaEquiv (σS i)) φ (Fin.zero_le (1 : Fin 2))
    have h₃ := indexMap_ne_none_iff ((congrArg (snglrTensorNerve.proj.app _) h₁.symm).trans (he i))
    refine indexMap_ne_none_congr (a := ⟨φ.unop.toOrderHom 0⟩) (b := ⟨φ.unop.toOrderHom 1⟩) ?_ rfl
      _ _ fun j => (not_congr (Eq.congr_left (congrFun h₂ j).symm)).trans (h₃ j)
    exact congrArg ULift.up (Fin.succAbove_last_apply (Fin.last (k + 1))).symm
  have hfill : ∀ a : Markings σS, ∃ G : Δ[k + 2] ⟶ E, (lastHorn k).ι ≫ G =
      memberAlong (σ a.1) ((lastHorn k).ι ≫ SSet.yonedaEquiv.symm a.2.1)
        (by rw [Category.assoc, yonedaEquiv_symm_forget a.2]; exact hσS a.1) ∧
      G ≫ f = SSet.yonedaEquiv.symm a.2.1 ≫ snglrMarkedNerve.member := fun a =>
    hf (k + 1) _ Fin.last_pos _ _ (memberAlong_comp _ _ _)
  choose G hG₀ hG using hfill
  choose P hP using hkeep.exists_map_eq hσSω hcard
  have hPμ : ∀ T, lastFace k ≫ SSet.yonedaEquiv.symm (P T).2.1 = SSet.yonedaEquiv.symm T.1 :=
    fun T => by
      refine SSet.yonedaEquiv.injective ((stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hP T
  have hfω : ∀ i, faceToHorn k ≫ σ i = ω₀ := fun i =>
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => hσω i d s _ rfl
  have hface : ∂Δ[k + 1].ι ≫ lastFace k = faceToHorn.{1} k ≫ (lastHorn k).ι :=
    (Subcomplex.lift_ι _ _).symm
  obtain ⟨ω, hω, hω₀, hωG⟩ := exists_extension_of_fillers yonedaEquiv_symm_forget
    (fun w hw => existsUnique_marking_of_boundary w hw) ω₀ hωS₀.symm
    (fun T => lastFace k ≫ G (P T)) (fun T => by rw [Category.assoc, hG, ← Category.assoc, hPμ])
    (fun T => by
      rw [reassoc_of% hface, hG₀, comp_memberAlong]
      exact memberAlong_congr (hfω _) (by rw [← reassoc_of% hface, hPμ]) _ _)
  refine ⟨ω, hω₀, ?_, fun i => ?_⟩
  · rw [← Category.assoc, hω, hωSτ]
  obtain ⟨b, hb, hb'⟩ := exists_glue_boundary (σ i) ω ((hfω i).trans hω₀.symm)
  have hbq : b ≫ q = ∂Δ[k + 2].ι ≫ σS i :=
    boundary_hom_ext ((reassoc_of% hb) q |>.trans (hσS i).symm)
      ((reassoc_of% hb') q |>.trans (hω.trans (hσSω i).symm))
  obtain ⟨σ', hσ', hσ'₀, -⟩ := exists_extension_of_fillers yonedaEquiv_symm_forget
    (fun w hw => existsUnique_marking_of_boundary w hw) b hbq (fun T => G ⟨i, T⟩)
    (fun T => hG ⟨i, T⟩) (fun T => by
      refine boundary_hom_ext ?_ ?_
      · refine (hG₀ ⟨i, T⟩).trans ?_
        rw [comp_memberAlong]
        exact memberAlong_congr hb.symm rfl _ _
      · let T' : {T : snglrMarkedNerve _⦋k + 1⦌ //
            snglrMarkedNerve.forget.app _ T = SSet.yonedaEquiv ωS} :=
          ⟨snglrMarkedNerve.map (lastOp k) T.1,
            (NatTrans.naturality_apply snglrMarkedNerve.forget _ _).trans ((congrArg _ T.2).trans
              ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg _ (hσSω i))))⟩
        have hT' : P T' = ⟨i, T⟩ := hkeep.eq_of_map_eq (hP T')
        refine (congrArg (fun a => lastFace k ≫ G a) hT'.symm).trans ((hωG T').symm.trans ?_)
        rw [comp_memberAlong]
        exact memberAlong_congr hb'.symm
          ((hPμ T').symm.trans (congrArg (fun a : Markings σS =>
            lastFace k ≫ SSet.yonedaEquiv.symm a.2.1) hT')) _ _)
  refine ⟨σ', ?_, ?_, ?_⟩
  · exact (congrArg (hornToBoundary k ≫ ·) hσ'₀).trans hb
  · rw [← Category.assoc, hσ', hσSτ]
  · exact (congrArg (faceToBoundary k ≫ ·) hσ'₀).trans hb'

end BManifold
