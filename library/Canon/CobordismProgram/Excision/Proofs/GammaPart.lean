import Canon.CobordismProgram.InfiniteLoop.Proofs.Functoriality
import Canon.CobordismProgram.StableGluing.Proofs.Excision
import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers

/-!
# The parts of the Γ-space of an infinite loop space over levelwise subsets of a spectrum

Levelwise subsets of a spectrum give a subdiagram of the Γ-space of its infinite loop space: the
simplices with a representative whose values lie in the subsets. It is the Γ-space of the spectrum
on the subsets, as the smash product with a finite pointed set keeps subspaces, and it turns
intersections into intersections.

## Main definitions

* `CobordismProgram.Excision.gammaDiagram E`: the Γ-space of `Ω^∞ E` as a diagram.
* `CobordismProgram.Excision.gammaPart R`: the part over levelwise subsets.
* `CobordismProgram.Excision.gammaPartIso R`: the part is the Γ-space of the subsets.

## Main results

* `CobordismProgram.Excision.isInducing_smashRestrict`
* `CobordismProgram.Excision.mem_gammaPart_iff`, `gammaPart_mono`, `gammaPart_inter`
-/

open CategoryTheory Simplicial Opposite Set Topology HigherCat CobordismLow
open CobordismProgram.StableGluing

noncomputable section

namespace CobordismProgram.Excision

/-- The Γ-space of the infinite loop space of a spectrum, as a diagram. -/
abbrev gammaDiagram (E : SequentialSpectrum.{0}) : Local.Diagram 0 :=
  CategoryTheory.Prod.fst _ _ ⋙ infiniteLoopGamma E

/-- The map of diagrams of a map of spectra. -/
abbrev gammaDiagramMap {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    gammaDiagram E ⟶ gammaDiagram E' :=
  Functor.whiskerLeft _ (infiniteLoopGammaMap f)

variable {Y : SequentialSpectrum.{0}} {R R' : ∀ k, Set (Y.space k)} {hb : ∀ k, Y.base k ∈ R k}
  {hR : ∀ k t y, y ∈ R k → Y.structMap k (t, y) ∈ R (k + 1)} {hb' : ∀ k, Y.base k ∈ R' k}
  {hR' : ∀ k t y, y ∈ R' k → Y.structMap k (t, y) ∈ R' (k + 1)}

variable (R hb hR) in
/-- The inclusion of the smash product of the subsets with a finite pointed set. -/
abbrev smashRestrict (m : ℕ) (k : ℕ) :
    C(((smashFiniteSet (restrict Y R hb hR)).obj m).space k,
      ((smashFiniteSet Y).obj m).space k) :=
  SequentialSpectrum.Hom.app ((smashFiniteSetMap restrictInclusion).app m) k

/-- A class lies in the smash product of the subsets when its vector does or it is collapsed. -/
theorem mk_mem_range_smashRestrict {m k : ℕ} (a : Y.space k) (i : Fin (m + 1)) :
    (Quot.mk _ (a, i) : ((smashFiniteSet Y).obj m).space k) ∈ range (smashRestrict R hb hR m k) ↔
      a ∈ R k ∨ i = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨⟨b, hbR⟩, j⟩, rfl⟩ := Quot.exists_rep z
    have key : ∀ {p q : Y.space k × Fin (m + 1)},
        Relation.EqvGen (fun p q => Y.IsCollapsed _ {0} k p ∧ Y.IsCollapsed _ {0} k q) p q →
          p = q ∨ Y.IsCollapsed _ {0} k q ∧ Y.IsCollapsed _ {0} k p := by
      intro p q hpq
      induction hpq with
      | rel _ _ h => exact Or.inr h.symm
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
      | trans _ _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | h₁
        · exact ih₂
        rcases ih₂ with rfl | h₂
        · exact Or.inr h₁
        · exact Or.inr ⟨h₂.1, h₁.2⟩
    rcases key (Quot.eqvGen_exact hz) with h | ⟨h, -⟩
    · obtain rfl : b = a := congrArg Prod.fst h
      exact Or.inl hbR
    · exact h.imp (fun h : a = Y.base k => h ▸ hb k) id
  · rintro (h | rfl)
    · exact ⟨Quot.mk _ (⟨a, h⟩, i), rfl⟩
    · exact ⟨Quot.mk _ (⟨Y.base k, hb k⟩, 0), Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩⟩

/-- The smash product of subspaces with a finite pointed set is a subspace. -/
theorem isInducing_smashRestrict (m k : ℕ) : IsInducing (smashRestrict R hb hR m k) := by
  classical
  refine ⟨le_antisymm (continuous_iff_le_induced.1 (smashRestrict R hb hR m k).continuous)
    fun W hW => ?_⟩
  let S := restrict Y R hb hR
  let π : S.space k × Fin (m + 1) → ((smashFiniteSet S).obj m).space k := Quot.mk _
  have hW₀ : IsOpen (π ⁻¹' W) := hW.preimage continuous_quot_mk
  have hO : ∀ i : Fin (m + 1), ∃ O : Set (Y.space k), IsOpen O ∧
      Subtype.val ⁻¹' O = (fun a : R k => π (a, i)) ⁻¹' W := fun i =>
    isOpen_induced_iff.1 (hW₀.preimage (show Continuous fun a : R k => (a, i) from by fun_prop))
  choose O hO hOR using hO
  have hmem : ∀ i a (ha : a ∈ R k), a ∈ O i ↔ π (⟨a, ha⟩, i) ∈ W := fun i a ha =>
    iff_of_eq (congrArg (fun U : Set (R k) => (⟨a, ha⟩ : R k) ∈ U) (hOR i))
  let c : Prop := π (⟨Y.base k, hb k⟩, 0) ∈ W
  have hc : ∀ i, Y.base k ∈ O i ↔ c := fun i => (hmem i _ (hb k)).trans
    (iff_of_eq (congrArg (· ∈ W) (Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩)))
  let P : Y.space k × Fin (m + 1) → Prop := fun p => if p.2 = 0 then c else p.1 ∈ O p.2
  have hP : ∀ p, Y.IsCollapsed _ {0} k p → (P p ↔ c) := fun p hp => by
    show (if p.2 = 0 then c else p.1 ∈ O p.2) ↔ c
    split_ifs with h
    · rfl
    · rw [show p.1 = Y.base k from hp.resolve_right h]
      exact hc _
  let W' : Set (((smashFiniteSet Y).obj m).space k) :=
    {z | Quot.lift P (fun p q h => propext ((hP p h.1).trans (hP q h.2).symm)) z}
  refine isOpen_induced_iff.2 ⟨W', ?_, ?_⟩
  · refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_prod_iff.2 fun a i hai => ?_)
    by_cases h : i = 0
    · refine ⟨univ, {i}, isOpen_univ, isOpen_discrete _, mem_univ _, rfl, ?_⟩
      rintro ⟨b, j⟩ ⟨-, rfl : j = i⟩
      show ite _ _ _
      rw [if_pos h]
      exact (if_pos h).mp hai
    · refine ⟨O i, {i}, hO i, isOpen_discrete _, (if_neg h).mp hai, rfl, ?_⟩
      rintro ⟨b, j⟩ ⟨hb', rfl : j = i⟩
      show ite _ _ _
      rw [if_neg h]
      exact hb'
  · refine Set.ext (Quot.ind fun ⟨⟨a, ha⟩, i⟩ => ?_)
    show (if i = 0 then c else a ∈ O i) ↔ π (⟨a, ha⟩, i) ∈ W
    split_ifs with h
    · subst h
      exact iff_of_eq (congrArg (· ∈ W) (Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩))
    · exact hmem i a ha

/-- The value of a simplex of loops at a point of the simplex and of the cube. -/
abbrev loopValue {E : SequentialSpectrum.{0}} {q : ℕ} {l : SimplexCategoryᵒᵖ}
    (x : ((loopSystem E).obj q).obj l) (t : stdSimplex ℝ (Fin (l.unop.len + 1)))
    (v : Fin q → unitInterval) : E.space q :=
  ((loopStage E q).toSSetObjEquiv l x t : GenLoop _ _ _) v

variable (R hb hR) in
/-- The part of the Γ-space over levelwise subsets. -/
def gammaPart : Local.Sub (gammaDiagram Y) :=
  Local.Sub.range (gammaDiagramMap (restrictInclusion (Y := Y) (R := R) (hb := hb) (hR := hR)))

/-- A simplex lies in the part when a representative has its values over the subsets. -/
theorem mem_gammaPart_iff {d : Local.Index 0} {l : SimplexCategoryᵒᵖ}
    (z : ((gammaDiagram Y).obj d).obj l) :
    (gammaPart R hb hR).Mem z ↔ ∃ (q : ℕ)
      (x : ((loopSystem ((smashFiniteSet Y).obj d.1)).obj q).obj l),
        (Limits.colimit.ι (loopSystem ((smashFiniteSet Y).obj d.1)) q).app l x = z ∧
          ∀ t v, loopValue x t v ∈ range (smashRestrict R hb hR d.1 q) := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop u
    exact ⟨q, _, (infiniteLoop_map_ι _ x).symm, fun t v => ⟨loopValue x t v, rfl⟩⟩
  · rintro ⟨q, x, rfl, hx⟩
    choose g hg using hx
    let S := (smashFiniteSet (restrict Y R hb hR)).obj d.1
    have hinj := smashFiniteSetMap_injective
      (restrictInclusion (Y := Y) (R := R) (hb := hb) (hR := hR))
      (fun _ => Subtype.val_injective) d.1 q
    have hc : Continuous fun p : stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin q → unitInterval) =>
        g p.1 p.2 := by
      refine (isInducing_smashRestrict d.1 q).continuous_iff.2 ?_
      refine Continuous.congr ?_ fun p => (hg p.1 p.2).symm
      exact continuous_eval.comp (((continuous_subtype_val.comp
        ((loopStage ((smashFiniteSet Y).obj d.1) q).toSSetObjEquiv l x).continuous).comp
          continuous_fst).prodMk continuous_snd)
    let G : C(stdSimplex ℝ (Fin (l.unop.len + 1)), C(Fin q → unitInterval, S.space q)) :=
      ContinuousMap.curry ⟨_, hc⟩
    let γ : C(stdSimplex ℝ (Fin (l.unop.len + 1)), loopStage S q) :=
      ⟨fun t => ⟨G t, fun v hv => hinj ((hg t v).trans
        ((((loopStage ((smashFiniteSet Y).obj d.1) q).toSSetObjEquiv l x t :
          GenLoop _ _ _).2 v hv).trans (SequentialSpectrum.Hom.app_base _ q).symm))⟩,
        G.continuous.subtype_mk _⟩
    refine ⟨(Limits.colimit.ι (loopSystem S) q).app l
      (((loopStage S q).toSSetObjEquiv l).symm γ), ?_⟩
    refine (infiniteLoop_map_ι _ _).trans (congrArg _ ?_)
    refine ((loopStage ((smashFiniteSet Y).obj d.1) q).toSSetObjEquiv l).injective
      (ContinuousMap.ext fun t => GenLoop.ext _ _ fun v => ?_)
    exact hg t v

/-- Parts over smaller subsets are smaller. -/
theorem gammaPart_mono (h : ∀ k, R k ⊆ R' k) : gammaPart R hb hR ≤ gammaPart R' hb' hR' := by
  rintro d l z hz
  obtain ⟨q, x, hx, hv⟩ := (mem_gammaPart_iff z).1 hz
  refine (mem_gammaPart_iff z).2 ⟨q, x, hx, fun t v => ?_⟩
  obtain ⟨⟨a, i⟩, e⟩ := Quot.exists_rep (loopValue x t v)
  have := hv t v
  rw [← e] at this ⊢
  exact (mk_mem_range_smashRestrict a i).2
    ((mk_mem_range_smashRestrict a i).1 this |>.imp (fun ha => h q ha) id)

/-- Values over the subsets stay there at later stages. -/
theorem loopValue_map_mem {m q r : ℕ} (hqr : q ≤ r) {l : SimplexCategoryᵒᵖ}
    {x : ((loopSystem ((smashFiniteSet Y).obj m)).obj q).obj l}
    (hx : ∀ t v, loopValue x t v ∈ range (smashRestrict R hb hR m q)) :
    ∀ t v, loopValue (((loopSystem ((smashFiniteSet Y).obj m)).map (homOfLE hqr)).app l x) t v ∈
      range (smashRestrict R hb hR m r) := by
  induction r, hqr using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl q) = 𝟙 q from rfl, CategoryTheory.Functor.map_id]
    exact hx
  | succ r hqr ih =>
    intro t v
    rw [show homOfLE (hqr.trans r.le_succ) = homOfLE hqr ≫ homOfLE r.le_succ from rfl,
      Functor.map_comp, NatTrans.comp_app_apply,
      show (loopSystem ((smashFiniteSet Y).obj m)).map (homOfLE r.le_succ) =
        TopCat.toSSet.map (loopStageSucc _ r) from Functor.ofSequence_map_homOfLE_succ _ r]
    obtain ⟨⟨a, i⟩, e⟩ := Quot.exists_rep (loopValue
      (((loopSystem ((smashFiniteSet Y).obj m)).map (homOfLE hqr)).app l x) t fun j => v j.succ)
    have h := ih t fun j => v j.succ
    rw [← e] at h
    replace h := (mk_mem_range_smashRestrict a i).1 h
    show ((smashFiniteSet Y).obj m).structMap r (v 0, loopValue
      (((loopSystem ((smashFiniteSet Y).obj m)).map (homOfLE hqr)).app l x) t fun j => v j.succ) ∈ _
    rw [← e]
    exact (mk_mem_range_smashRestrict _ i).2 (h.imp (hR r _ a) id)

/-- The part over intersections is the intersection of the parts. -/
theorem gammaPart_inter {Q : ∀ k, Set (Y.space k)} {hbQ : ∀ k, Y.base k ∈ Q k}
    {hQ : ∀ k t y, y ∈ Q k → Y.structMap k (t, y) ∈ Q (k + 1)} (h : ∀ k, Q k = R k ∩ R' k) :
    gammaPart Q hbQ hQ = Local.Sub.inter (gammaPart R hb hR) (gammaPart R' hb' hR') := by
  refine le_antisymm (fun d l z hz => ⟨gammaPart_mono (fun k => by simp [h]) z hz,
    gammaPart_mono (fun k => by simp [h]) z hz⟩) fun d l z hz => ?_
  obtain ⟨q, x, hx, hxv⟩ := (mem_gammaPart_iff z).1 hz.1
  obtain ⟨q', y, hy, hyv⟩ := (mem_gammaPart_iff z).1 hz.2
  obtain ⟨r, hr, hr', e⟩ := ι_infiniteLoop_eq_iff.1 (hx.trans hy.symm)
  refine (mem_gammaPart_iff z).2 ⟨r, ((loopSystem _).map (homOfLE hr)).app l x, ?_, fun t v => ?_⟩
  · rw [← hx, ← NatTrans.comp_app_apply, Limits.colimit.w]
  have h₁ := loopValue_map_mem hr hxv t v
  have h₂ := loopValue_map_mem hr' hyv t v
  rw [← e] at h₂
  obtain ⟨⟨a, i⟩, e'⟩ := Quot.exists_rep
    (loopValue (((loopSystem _).map (homOfLE hr)).app l x) t v)
  rw [← e'] at h₁ h₂ ⊢
  replace h₁ := (mk_mem_range_smashRestrict a i).1 h₁
  replace h₂ := (mk_mem_range_smashRestrict a i).1 h₂
  refine (mk_mem_range_smashRestrict a i).2 ?_
  rw [h, Set.mem_inter_iff]
  tauto

variable (R hb hR) in
/-- The part is the Γ-space of the spectrum on the subsets. -/
def gammaPartIso : gammaDiagram (restrict Y R hb hR) ≅ (gammaPart R hb hR).toDiagram :=
  @asIso _ _ _ _ (Local.Sub.lift (gammaDiagramMap restrictInclusion) (gammaPart R hb hR)
      fun u => ⟨u, rfl⟩)
    (Local.Sub.isIso_lift _ _ _
      (fun {d l} => infiniteLoopGammaMap_injective restrictInclusion
        (fun _ => Subtype.val_injective) d.1 l) fun _ hz => hz)

/-- The identification commutes with the inclusions of bigger subsets. -/
theorem gammaDiagramMap_restrictMono_comp (h : ∀ k, R k ⊆ R' k) :
    gammaDiagramMap (restrictMono h : restrict Y R hb hR ⟶ restrict Y R' hb' hR') ≫
        (gammaPartIso R' hb' hR').hom =
      (gammaPartIso R hb hR).hom ≫ Local.Sub.homOfLE (gammaPart_mono h) := by
  ext d l u
  refine Subtype.ext ?_
  exact ConcreteCategory.congr_hom (congrArg (fun g : gammaDiagram (restrict Y R hb hR) ⟶
    gammaDiagram Y => (g.app d).app l) ((congrArg (Functor.whiskerLeft _)
      ((infiniteLoopGammaMap_comp (restrictMono h) restrictInclusion).symm.trans
        (congrArg infiniteLoopGammaMap (restrictMono_comp_inclusion h)))).trans rfl)) u

end CobordismProgram.Excision
