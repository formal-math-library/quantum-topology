import Canon.CobordismProgram.InfiniteLoop.Proofs.Functoriality
import Canon.CobordismProgram.InfiniteLoop.Proofs.SingularProblems
import Canon.CobordismProgram.SphereGamma.Proofs.Special
import Canon.CobordismProgram.BaseChange.Proofs.TotalLift
import Canon.Lemmas.CobordismProgram.InfiniteLoop.Families
import Canon.Lemmas.CobordismProgram.InfiniteLoop.JoinCube
import Canon.Lemmas.CobordismProgram.StableGluing.Bijective
import Canon.Lemmas.StableHomotopy.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Stable weak equivalences give weak equivalences of infinite loop spaces

A map of spectra that is bijective on stable homotopy groups lifts stably: a family of loops of
the target over a simplex, lifted over the boundary, becomes after suspensions homotopic relative
to the boundary to the image of a family of loops of the source. So it induces a weak equivalence
of infinite loop spaces and, these being the first levels of special Γ-spaces, of the Γ-spaces.

## Main results

* `CobordismProgram.isWeakEquivalence_infiniteLoop_map`
* `CobordismProgram.isWeakEquivalence_infiniteLoopGammaMap`
-/

open CategoryTheory Limits HigherCat MonoidalCategory CartesianMonoidalCategory Simplicial
open Opposite Set
open SequentialSpectrum CobordismProgram.StableGluing CobordismProgram.SphereGamma WeakEquivalence
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram

variable {E E' : SequentialSpectrum.{0}} (f : E ⟶ E')

/-- A stably solvable lifting problem of a family of loops over a simplex deforms, in the infinite
loop space, to a solved one. -/
theorem exists_deformedLift_of_solvable {l : ℕ} (c : Simplex l ≃ₜ (Fin l → I))
    (hc : ∀ x, x ∈ simplexBoundary l ↔ c x ∈ Cube.boundary (Fin l)) {k m : ℕ}
    {γ : (Fin m → I) → E.space k} {H : (Fin m → I) → E'.space k}
    (h : Solvable f (fun _ => univ) k m γ H) :
    ∀ (e : Fin k ⊕ Fin l ≃ Fin m) (a : C(simplexBoundary l, loopStage E k))
      (b : C(Simplex l, loopStage E' k)),
      (∀ s, loopStageMap f k (a s) = b s.1) →
      (∀ (s : simplexBoundary l) x, (fun i => x (e (.inr i))) = c s.1 →
        γ x = a s fun i => x (e (.inl i))) →
      (∀ x, (fun i => x (e (.inl i))) ∈ Cube.boundary (Fin k) → γ x = E.base k) →
      (∀ x, H x = b (c.symm fun i => x (e (.inr i))) fun i => x (e (.inl i))) →
      ∃ (L : (Δ[l] : SSet.{0}) ⟶ infiniteLoop.obj E)
        (G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ infiniteLoop.obj E'),
        ∂Δ[l].ι ≫ L = singularBoundary a ≫ loopClass E k ∧
        SSet.ι₀ ≫ G = ofMap b ≫ loopClass E' k ∧
        SSet.ι₁ ≫ G = L ≫ infiniteLoop.map f ∧
        ∂Δ[l].ι ▷ Δ[1] ≫ G = fst _ _ ≫
          (singularBoundary a ≫ loopClass E k) ≫ infiniteLoop.map f := by
  induction h with
  | @solved k m γ H S =>
    obtain ⟨S⟩ := S
    intro e a b hab hγa hγ0 hH
    let J : C(Simplex l × (Fin k → I), Fin m → I) :=
      (joinCube e).comp ⟨fun p => (p.2, c p.1), by fun_prop⟩
    have hJl : ∀ p, (fun i => J p (e (.inl i))) = p.2 := fun p => joinCube_inl e _
    have hJr : ∀ p, (fun i => J p (e (.inr i))) = c p.1 := fun p => joinCube_inr e _
    have hJv : ∀ s v, v ∈ Cube.boundary (Fin k) → J (s, v) ∈ Cube.boundary (Fin m) :=
      fun s v hv => joinCube_mem_boundary e (Or.inl hv)
    have hHb : ∀ s v, H (J (s, v)) = b s v := fun s v => by
      rw [hH, hJl, hJr, c.symm_apply_apply]
    let gen : ∀ {P : Type} [TopologicalSpace P] (E : SequentialSpectrum.{0})
        (g : C(P × (Fin k → I), E.space k)),
        (∀ q v, v ∈ Cube.boundary (Fin k) → g (q, v) = E.base k) → C(P, loopStage E k) :=
      fun E g hg => ⟨fun q => ⟨g.curry q, fun v hv => hg q v hv⟩,
        g.curry.continuous.subtype_mk _⟩
    let G : C(Simplex l, loopStage E k) :=
      gen E ((⟨S.lift, S.continuous_lift⟩ : C(_, _)).comp J) fun s v hv =>
        (S.lift_boundary _ (hJv s v hv)).trans (hγ0 _ ((hJl (s, v)).symm ▸ hv))
    let K : C(Simplex l × I, loopStage E' k) :=
      gen E' ((⟨S.homotopy, S.continuous_homotopy⟩ : C(_, _)).comp
        ⟨fun p => (p.1.2, J (p.1.1, p.2)), by fun_prop⟩) fun q v hv =>
          (S.homotopy_boundary _ _ (hJv q.1 v hv)).trans ((hHb _ _).trans ((b q.1).2 v hv))
    have hG : ∀ s : simplexBoundary l, G s.1 = a s := fun s => GenLoop.ext _ _ fun v =>
      (S.lift_boundary _ (joinCube_mem_boundary e (Or.inr ((hc _).1 s.2)))).trans
        ((hγa s _ (hJr (s.1, v))).trans (congrArg (a s) (hJl (s.1, v))))
    have hK : ∀ (s : simplexBoundary l) t, K (s.1, t) = b s.1 := fun s t =>
      GenLoop.ext _ _ fun v =>
        (S.homotopy_boundary _ _ (joinCube_mem_boundary e (Or.inr ((hc _).1 s.2)))).trans
          (hHb _ _)
    have hg := loopClass_map f k
    refine ⟨ofMap G ≫ loopClass E k,
      singularHomotopy K ≫ loopClass E' k, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, ι_comp_ofMap]
      exact congrArg (fun a => singularBoundary a ≫ loopClass E k)
        (ContinuousMap.ext hG)
    · exact congrArg (· ≫ loopClass E' k) (ι₀_singularHomotopy K b fun s =>
        GenLoop.ext _ _ fun v => (S.homotopy_zero _).trans (hHb s v))
    · rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc, ofMap_comp_map]
      exact congrArg (· ≫ loopClass E' k) (ι₁_singularHomotopy K _ fun s =>
        GenLoop.ext _ _ fun v => S.homotopy_one _)
    · rw [← Category.assoc, whiskerRight_singularHomotopy K
        (b.comp ⟨Subtype.val, continuous_subtype_val⟩) hK, Category.assoc, Category.assoc, hg,
        ← Category.assoc (singularBoundary a), singularBoundary_comp_map]
      exact congrArg (fun a => fst _ _ ≫ singularBoundary a ≫ loopClass E' k)
        (ContinuousMap.ext fun s => (hab s).symm)
  | @suspended k m γ H _ ih =>
    intro e a b hab hγa hγ0 hH
    obtain ⟨L, G, h₁, h₂, h₃, h₄⟩ := ih (succSplit e) ((loopStageSucc E k).hom.comp a)
      ((loopStageSucc E' k).hom.comp b)
      (fun s => (Hom.mapLoop_suspendLoop f k k (a s)).trans
        (congrArg (E'.suspendLoop k k) (hab s)))
      (fun s x hx => congrArg (fun z => E.structMap k (x 0, z))
        (hγa s (fun i => x i.succ) hx))
      (fun x hx => by
        obtain ⟨i, hi⟩ := hx
        induction i using Fin.cases with
        | zero => exact suspend_end γ hi
        | succ i =>
          exact (congrArg (fun z => E.structMap k (x 0, z))
            (hγ0 (fun i => x i.succ) ⟨i, hi⟩)).trans (E.structMap_base k _))
      (fun x => congrArg (fun z => E'.structMap k (x 0, z)) (hH fun i => x i.succ))
    have hs : singularBoundary ((loopStageSucc E k).hom.comp a) ≫
        loopClass E (k + 1) = singularBoundary a ≫ loopClass E k := by
      rw [← singularBoundary_comp_map, Category.assoc, loopClass_succ]
    refine ⟨L, G, h₁.trans hs, h₂.trans ?_, h₃, h₄.trans (by rw [hs])⟩
    rw [← ofMap_comp_map, Category.assoc, loopClass_succ]

open Classical in
/-- **Stable weak equivalences give weak equivalences of infinite loop spaces.** -/
theorem isWeakEquivalence_infiniteLoop_map (hf : weakEquivalences f) :
    HigherCat.IsWeakEquivalence (infiniteLoop.map f) := by
  have hA := colimit.isColimit (loopSystem E)
  have hB := colimit.isColimit (loopSystem E')
  rw [← HigherCat.Bridge.isWeakEquivalence_iff]
  refine Canon.isWeakEquivalence_of_deformed_lifts (infiniteLoop.map f) (fst _ _) (fst _ _)
    (by simp [SSet.ι₀]) (by simp [SSet.ι₀]) (whiskerRight_fst _ _) fun l u τ huτ => ?_
  obtain ⟨p, u', rfl⟩ := exists_stage hA u
  obtain ⟨q, τ', rfl⟩ := exists_stage hB τ
  let u₁ := u' ≫ (loopSystem E).map (homOfLE (le_max_left p q))
  let τ₁ := τ' ≫ (loopSystem E').map (homOfLE (le_max_right p q))
  obtain ⟨n, hn, heq⟩ := exists_stage_eq hB (u₁ ≫ (loopSystemMap f).app _) (∂Δ[l].ι ≫ τ₁) (by
    simp only [u₁, τ₁, Category.assoc, NatTrans.naturality_assoc, colimit.cocone_ι, colimit.w]
    simpa [infiniteLoop] using huτ)
  obtain ⟨a, ha⟩ := exists_eq_singularBoundary (Z := loopStage E n)
    (u₁ ≫ (loopSystem E).map (homOfLE hn))
  let b : C(Simplex l, loopStage E' n) :=
    toMap (Z := loopStage E' n) (τ₁ ≫ (loopSystem E').map (homOfLE hn))
  have hb : ofMap b = τ₁ ≫ (loopSystem E').map (homOfLE hn) := toMap_injective (toMap_ofMap b)
  have hab : ∀ s, loopStageMap f n (a s) = b s.1 := by
    have e : singularBoundary a ≫ TopCat.toSSet.map (loopStageMap f n) = ∂Δ[l].ι ≫ ofMap b := by
      rw [ha, hb, Category.assoc]
      refine Eq.trans ?_ (heq.trans (Category.assoc _ _ _))
      rw [Category.assoc]
      exact congrArg (u₁ ≫ ·) ((loopSystemMap f).naturality (homOfLE hn))
    rw [singularBoundary_comp_map, ι_comp_ofMap] at e
    exact fun s => DFunLike.congr_fun (singularBoundary_injective e) s
  obtain ⟨c, hc⟩ := BaseChange.exists_simplex_homeomorph_cube l
  let e := finSumFinEquiv (m := n) (n := l)
  let γ : (Fin (n + l) → I) → E.space n := fun x =>
    if hs : c.symm (fun i => x (e (.inr i))) ∈ simplexBoundary l then
      a ⟨_, hs⟩ fun i => x (e (.inl i)) else E.base n
  let H : (Fin (n + l) → I) → E'.space n := fun x =>
    b (c.symm fun i => x (e (.inr i))) fun i => x (e (.inl i))
  have hr : Continuous fun x : Fin (n + l) → I => c.symm fun i => x (e (.inr i)) :=
    c.symm.continuous.comp (continuous_pi fun i => continuous_apply _)
  have hl : Continuous fun (x : Fin (n + l) → I) i => x (e (.inl i)) :=
    continuous_pi fun i => continuous_apply _
  have hγ0 : ∀ x, (fun i => x (e (.inl i))) ∈ Cube.boundary (Fin n) →
      γ x = E.base n := fun x hx => by
    simp only [γ]
    split_ifs with hs
    · exact (a ⟨_, hs⟩).2 _ hx
    · rfl
  have hsplit : Cube.boundary (Fin (n + l)) ⊆ {x | c.symm (fun i => x (e (.inr i))) ∈
      simplexBoundary l} ∪ {x | (fun i => x (e (.inl i))) ∈ Cube.boundary (Fin n)} := by
    rintro x ⟨i, hi⟩
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · exact Or.inr ⟨j, hi⟩
    · exact Or.inl ((hc _).2 (by rw [c.apply_symm_apply]; exact ⟨j, hi⟩))
  have hγc : ContinuousOn γ (Cube.boundary (Fin (n + l))) := by
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ ?_
      ((isClosed_cubeBoundary n).preimage hl)) hsplit
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuous_eval.comp ((a.continuous.comp ((hr.comp continuous_subtype_val).subtype_mk
        fun x => x.2)).prodMk (hl.comp continuous_subtype_val)))).congr fun x => ?_
      show _ = γ x.1
      simp only [γ]
      rw [dif_pos (show c.symm _ ∈ simplexBoundary l from x.2)]
      rfl
    · exact continuousOn_const.congr fun x hx => hγ0 x hx
    · have : IsClosed (simplexBoundary l) := by
        rw [show simplexBoundary l = c ⁻¹' Cube.boundary (Fin l) from Set.ext hc]
        exact (isClosed_cubeBoundary l).preimage c.continuous
      exact this.preimage hr
  have hHc : Continuous H := continuous_eval.comp ((b.continuous.comp hr).prodMk hl)
  have hγa : ∀ (s : simplexBoundary l) x, (fun i => x (e (.inr i))) = c s.1 →
      γ x = a s fun i => x (e (.inl i)) := fun s x hx => by
    have hs : c.symm (fun i => x (e (.inr i))) = s.1 := by rw [hx, c.symm_apply_apply]
    simp only [γ]
    rw [dif_pos (hs.symm ▸ s.2)]
    exact congrArg (fun z => a z _) (Subtype.ext hs)
  have hfac : ∀ x ∈ Cube.boundary (Fin (n + l)), Hom.app f n (γ x) = H x := fun x hx => by
    rcases hsplit hx with hs | hv
    · simp only [γ]
      rw [dif_pos (show c.symm _ ∈ simplexBoundary l from hs)]
      exact congrArg (fun z : loopStage E' n => z fun i => x (e (.inl i))) (hab ⟨_, hs⟩)
    · rw [hγ0 x hv, f.app_base]
      exact ((b _).2 _ hv).symm
  obtain ⟨L, G, h₁, h₂, h₃, h₄⟩ := exists_deformedLift_of_solvable f c hc
    (liftsStably_of_weakEquivalence f hf n (n + l) γ H hγc hHc (fun _ => trivial) hfac) e a b hab
    hγa hγ0 fun _ => rfl
  have hu : singularBoundary a ≫ loopClass E n = u' ≫ colimit.ι (loopSystem E) p :=
    (congrArg (· ≫ loopClass E n) ha).trans ((comp_map_loopClass hn u₁).trans
      (comp_map_loopClass (le_max_left p q) u'))
  have hτ : ofMap b ≫ loopClass E' n = τ' ≫ colimit.ι (loopSystem E') q :=
    (congrArg (· ≫ loopClass E' n) hb).trans ((comp_map_loopClass hn τ₁).trans
      (comp_map_loopClass (le_max_right p q) τ'))
  have fst₁ : ∀ {X Y : SSet.{0}} (g : X ⟶ Y), g ≫ SSet.ι₁ ≫ fst Y Δ[1] = g := fun g => by
    simp [SSet.ι₁]
  have hS : ∀ (i : (∂Δ[l] : SSet.{0}) ⟶ (∂Δ[l] : SSet.{0}) ⊗ Δ[1]), i ≫ fst _ _ = 𝟙 _ →
      i ≫ fst _ _ ≫ singularBoundary a ≫ loopClass E n = singularBoundary a ≫ loopClass E n :=
    fun i hi => by rw [reassoc_of% hi]
  refine ⟨L, G, fst _ _ ≫ singularBoundary a ≫ loopClass E n,
    (hS _ (by simp [SSet.ι₀])).trans (hu.trans (fst₁ _).symm),
    (hS _ (by simp [SSet.ι₁])).trans h₁.symm, h₂.trans (hτ.trans (fst₁ _).symm), h₃,
    h₄.trans (Category.assoc _ _ _).symm⟩

/-- A spectrum is its smash product with `⟨1⟩`: the inclusion as the one copy. -/
def oneCopy (E : SequentialSpectrum.{0}) : E ⟶ (smashFiniteSet E).obj (1 : ℕ) where
  app _ := ⟨fun x => Quot.mk _ (x, (1 : Fin 2)),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩
  app_base _ := Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
  app_structMap _ _ _ := rfl

/-- The one copy is everything. -/
theorem isIso_oneCopy (E : SequentialSpectrum.{0}) : IsIso (oneCopy E) := by
  refine ⟨{ app := fun n => ⟨Quot.lift
      (fun p : E.space n × Fin 2 => if p.2 = 1 then p.1 else E.base n) ?_, ?_⟩
            app_base := ?_, app_structMap := ?_ }, ?_, ?_⟩
  · intro p q h
    have key : ∀ r : E.space n × Fin 2, E.IsCollapsed (Fin 2) {0} n r →
        (if r.2 = 1 then r.1 else E.base n) = E.base n := fun r hr => by
      rcases hr with h | h
      · simp [h]
      · simp [Set.mem_singleton_iff.1 h]
    exact (key p h.1).trans (key q h.2).symm
  · refine continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun z => ?_)
    by_cases hz : z = 1
    · simp only [hz, if_true]
      exact continuous_id
    · simpa [hz] using continuous_const
  · intro n
    show (if (0 : Fin 2) = 1 then E.base n else E.base n) = E.base n
    exact ite_self _
  · intro n t
    refine Quot.ind fun p => ?_
    show (if p.2 = 1 then E.structMap n (t, p.1) else E.base (n + 1)) =
      E.structMap n (t, if p.2 = 1 then p.1 else E.base n)
    split_ifs <;> simp [E.structMap_base]
  · refine SequentialSpectrum.hom_ext fun {n} x => ?_
    show (if (1 : Fin 2) = 1 then x else E.base n) = x
    exact if_pos rfl
  · refine SequentialSpectrum.hom_ext fun {n} => Quot.ind fun ⟨x, z⟩ => ?_
    show Quot.mk _ ((if z = (1 : Fin 2) then x else E.base n), (1 : Fin 2)) = Quot.mk _ (x, z)
    fin_cases z
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
    · rfl

/-- **Stable weak equivalences give levelwise weak equivalences of the Γ-spaces of infinite loop
spaces.** -/
theorem isWeakEquivalence_infiniteLoopGammaMap (hf : weakEquivalences f) (m : SegalGamma) :
    HigherCat.IsWeakEquivalence ((infiniteLoopGammaMap f).app m) := by
  obtain ⟨m, rfl⟩ : ∃ k : ℕ, (show SegalGamma from k) = m := ⟨m, rfl⟩
  have := isIso_oneCopy E
  have := isIso_oneCopy E'
  have e₁ : (smashFiniteSetMap f).app (1 : ℕ) = inv (oneCopy E) ≫ f ≫ oneCopy E' :=
    (IsIso.eq_inv_comp _).2 (SequentialSpectrum.hom_ext fun {_} _ => rfl)
  have h₁ : HigherCat.IsWeakEquivalence ((infiniteLoopGammaMap f).app (1 : ℕ)) := by
    show HigherCat.IsWeakEquivalence (infiniteLoop.map ((smashFiniteSetMap f).app (1 : ℕ)))
    refine isWeakEquivalence_infiniteLoop_map _ ?_
    rw [e₁]
    exact weakEquivalences.comp_mem _ _ (weakEquivalences_of_isIso _)
      (weakEquivalences.comp_mem _ _ hf (weakEquivalences_of_isIso _))
  refine IsWeakEquivalence.of_comp_right ((isSegalSpecial_infiniteLoopGamma E').segal m) ?_
  have e : (infiniteLoopGammaMap f).app (m : ℕ) ≫ Pi.lift (fun β : Fin m =>
        (infiniteLoopGamma E').map (SegalGamma.segalMorphism m β)) =
      Pi.lift (fun β : Fin m => (infiniteLoopGamma E).map (SegalGamma.segalMorphism m β)) ≫
        Limits.Pi.map fun _ => (infiniteLoopGammaMap f).app (1 : ℕ) :=
    Pi.hom_ext _ _ fun β => by simp
  rw [e]
  exact ((isSegalSpecial_infiniteLoopGamma E).segal m).comp
    ((Bridge.isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_piMap _ fun _ =>
      (Bridge.isWeakEquivalence_iff _).2 h₁))

end CobordismProgram
