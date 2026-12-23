import Canon.Lemmas.Checks.HeckeAction.ConstantFamily
import Canon.Lemmas.InfinityCat.ModuleUnit.FreeLinearFunctor
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# A family in which no colour acts

Pointed finite sets, as sets with a marked point on which no point acts, have all the properties of
a module but values for the operations that act.

## Main results

* `LanglandsStatement.ConstantAction.not_isCoCartesianFibration_idle`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

/-- Pointed sets as sets with a marked point on which no point acts. -/
def idle : NFin.{u} ⟶ NMarked.{u} Unit :=
  nerveMap MarkedFin.unmarked

/-- The family lies over the pointed sets. -/
theorem idle_comp : 𝟙 NFin.{u} ≫ 𝟙 _ = idle.{u} ≫ NMarked.collapse :=
  (Category.comp_id _).trans
    (congrArg (fun F : FinPtd.{u} ⥤ FinPtd.{u} => nerveMap F) MarkedFin.unmarked_collapse).symm

/-- A map that makes no point act comes from a pointed map. -/
theorem unmarked_map_collapse {m n : ℕ} (f : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n)
    (hf : ∀ i, f i ≠ MarkedPos.marked ()) :
    MarkedFin.unmarked.map (MarkedFin.collapse.map f) = f := by
  funext (i : Fin m)
  change (MarkedPos.elem? (f i)).map Sum.inr = f i
  rcases h : f i with _ | a | j
  · rfl
  · exact absurd h (hf i)
  · rfl

/-- A functor that lifts isomorphisms out of the values of objects gives an isofibration of
nerves. -/
theorem isIsofibration_nerveMap {C D : Type u} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)
    (h : ∀ (x : C) (y : D) (f : F.obj x ⟶ y) [IsIso f], ∃ (x' : C) (e : x ⟶ x'), IsIso e ∧
      ComposableArrows.mk₁ (F.map e) = ComposableArrows.mk₁ f) :
    InfinityCat.IsIsofibration (nerveMap F) := by
  refine ⟨inferInstance, inferInstance, innerFibration_nerveMap _, fun x y f hf => ?_⟩
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨w, hfw⟩ : ∃ w : F.obj x ⟶ y, f.edge = ComposableArrows.mk₁ w :=
    ⟨nerve.homEquiv (Edge.mk f.edge (f.src_eq.trans (ComposableArrows.ext₀ rfl))
      f.tgt_eq : (nerve _).Edge (nerveEquiv.symm _) (nerveEquiv.symm _)),
      (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply _)).symm⟩
  have : IsIso w := by
    have := (nerve.nonempty_invStruct_iff f).1 hf
    rwa [hfw] at this
  obtain ⟨x', e, _, he⟩ := h x y w
  exact ⟨nerveEquiv.symm x', nerve.edgeMk e, nerve.nonempty_invStruct_edgeMk e,
    (nerveMap_app_mk₁ _ _).trans (he.trans hfw.symm)⟩

theorem isIsofibration_idle : InfinityCat.IsIsofibration idle.{u} := by
  refine isIsofibration_nerveMap _ ?_
  rintro ⟨m⟩ ⟨n⟩ (f : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n) (_ : IsIso f)
  refine ⟨_, MarkedFin.collapse.map f, Functor.map_isIso _ f, congrArg ComposableArrows.mk₁
    (unmarked_map_collapse f fun i hi => ?_)⟩
  have h := congrFun (IsIso.hom_inv_id f) i
  change MarkedPos.bind (f i) (inv f) = MarkedPos.elem i at h
  rw [hi] at h
  exact nomatch h

/-- No map in which a point acts has a value. -/
theorem not_isCoCartesianFibration_idle : ¬ IsCoCartesianFibration idle.{u} := fun h => by
  obtain ⟨e, -, he, -⟩ := h.2 (NFin.pt 1) (ComposableArrows.mk₁ (fun _ => MarkedPos.marked () :
    MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) (ComposableArrows.ext₀ rfl)
  obtain ⟨⟨m⟩, ⟨n⟩, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  replace he := (nerveMap_app_mk₁ MarkedFin.unmarked g).symm.trans he
  obtain rfl : m = 1 :=
    congrArg (fun w : ComposableArrows (MarkedFin.{u} Unit) 1 => (w.obj 0).card) he
  obtain rfl : n = 0 :=
    congrArg (fun w : ComposableArrows (MarkedFin.{u} Unit) 1 => (w.obj 1).card) he
  have h : MarkedFin.unmarked.map g = fun _ => MarkedPos.marked () := eq_of_heq (congr_arg_heq
    (fun w : ComposableArrows (MarkedFin.{u} Unit) 1 => w.hom) he)
  have hg : ∀ x : Option (Fin 0), x.map Sum.inr ≠ (MarkedPos.marked () : MarkedPos Unit 0) := by
    rintro (_ | j)
    · exact (Option.some_ne_none _).symm
    · exact j.elim0
  exact hg _ (congrFun h (0 : Fin 1))

/-- Forgetting all points has a value. -/
theorem isCoCartesianEdge_idle_forget (n : ℕ) : IsCoCartesianEdge idle.{u}
    (ComposableArrows.mk₁ (fun _ => none : FinPtd.of.{u} n ⟶ FinPtd.of 0)) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff MarkedFin.unmarked.{u} _).2 fun z g w hw => ?_
  refine ⟨fun i : Fin 0 => i.elim0, ⟨funext fun i : Fin 0 => i.elim0, funext fun (i : Fin n) => ?_⟩,
    fun _ _ => funext fun i : Fin 0 => i.elim0⟩
  have h := congrFun hw i
  change (none : MarkedPos Unit _) = (g i).map Sum.inr at h
  change none = g i
  rcases hg : g i with _ | j
  · rfl
  · rw [hg] at h
    exact (Option.some_ne_none _ h.symm).elim

/-- The fibres of a monomorphism have at most one point. -/
theorem hom_fibre_ext_of_mono {K X S : SSet.{u}} (p : X ⟶ S) [Mono p] {v : S _⦋0⦌}
    (f g : K ⟶ fibre p v) : f = g :=
  (cancel_mono (fibre p v).ι).1 ((cancel_mono p).1 (by
    simp only [Category.assoc, fibre_ι_comp, comp_const]))

/-- Maps between simplicial sets with one point are equivalences. -/
theorem isEquivalence_of_forall_eq {X Y : SSet.{u}} [Quasicategory X] (f : X ⟶ Y) (x : X _⦋0⦌)
    (hX : ∀ a b : X ⟶ X, a = b) (hY : ∀ a b : Y ⟶ Y, a = b) : IsEquivalence f :=
  @isEquivalence_of_isIso _ _ f ⟨const x, hX _ _, hY _ _⟩ _

instance mono_idle : Mono idle.{u} :=
  have : Mono (idle.{u} ≫ NMarked.collapse) :=
    idle_comp.{u} ▸ mono_comp (𝟙 NFin.{u}) (𝟙 NFin.{u})
  mono_of_mono _ NMarked.collapse

/-- The Segal condition holds. -/
theorem segal_idle (n : ℕ) :
    ∃ F : (fibre idle.{u} (NMarked.pt n) : SSet.{u}) ⟶ fibre idle.{u} (NMarked.pt 0),
      IsAssociatedFunctor idle (NMarked.forgetEdge Unit n) F ∧
        IsEquivalence
          (lift (fibreMapOver NMarked.collapse (𝟙 NFin) idle_comp (NMarked.pt n)) F) := by
  have mem : ∀ k : ℕ, NFin.pt.{u} k ∈ (fibre idle.{u} (NMarked.pt k)).obj (op ⦋0⦌) := fun k =>
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  have := isIsofibration_idle.{u}.2.2.1
  have := quasicategory_fibre idle.{u} (NMarked.pt n)
  let e : NFin.{u} _⦋1⦌ := ComposableArrows.mk₁ (fun _ => none : FinPtd.of.{u} n ⟶ FinPtd.of 0)
  have he : idle.app _ e = (NMarked.forgetEdge Unit n).edge := nerveMap_app_mk₁ MarkedFin.unmarked _
  refine ⟨const ⟨_, mem 0⟩, ⟨snd _ _ ≫ SSet.yonedaEquiv.symm e, ⟨?_, fun k => ?_⟩, ?_, ?_⟩,
    isEquivalence_of_forall_eq _ ⟨_, mem n⟩ (hom_fibre_ext_of_mono _) fun a b =>
      CartesianMonoidalCategory.hom_ext _ _ (hom_fibre_ext_of_mono _ _ _)
        (hom_fibre_ext_of_mono _ _ _)⟩
  · rw [Category.assoc, SSet.yonedaEquiv_symm_comp, he]
  · rw [component_snd_yonedaEquiv_symm]
    exact isCoCartesianEdge_idle_forget n
  · rw [ι₀_snd_yonedaEquiv_symm, ← cancel_mono idle, fibre_ι_comp, const_comp]
    exact congrArg const (ComposableArrows.ext₀ rfl)
  · rw [ι₁_snd_yonedaEquiv_symm, ← cancel_mono idle, Category.assoc, fibre_ι_comp, const_comp,
      comp_const]
    exact congrArg const (ComposableArrows.ext₀ rfl)

end LanglandsStatement.ConstantAction

end
