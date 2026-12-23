import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Sequential colimits along ladders that commute up to homotopy

A family of weak homotopy equivalences between the stages of two sequences of simplicial sets
that commutes with the maps of the sequences up to homotopy still makes the two colimits weakly
homotopy equivalent.  The source is replaced by its mapping telescope, on which the ladder
commutes strictly, and the target by a sequence of Kan complexes, in which the homotopies are
single cylinders.

## Main results

* `CobordismProgram.anodyne_ι₁`: the end of a cylinder is anodyne.
* `CobordismProgram.exists_span_of_homotopy_ladder`: the zigzag of weak homotopy equivalences.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace CobordismProgram

open HigherCat

/-- The inclusion of an end of a cylinder is an anodyne extension. -/
theorem anodyne_lift_id_const (X : SSet.{u}) (i : Fin 2) :
    SSet.anodyneExtensions (lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) :
      X ⟶ X ⊗ Δ[1]) := by
  obtain ⟨c, -⟩ := exists_comp_hornOne_ι_eq_const X i
  have : IsIso (lift (𝟙 X) c) :=
    ⟨⟨fst _ _, lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _
      (by simp) (hornOne_hom_ext i _ _)⟩⟩
  have e : lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 X) c ≫ X ◁ Λ[1, i].ι := by
    rw [← fst_comp_lift_id_const_eq_whiskerLeft_hornOne_ι, lift_fst_assoc, Category.id_comp]
  rw [e]
  exact SSet.anodyneExtensions.comp_mem _ _ (SSet.anodyneExtensions.of_isIso _)
    ((SSet.anodyneExtensions.horn_ι i).whiskerLeft X)

/-- The end `1` of a cylinder is an anodyne extension. -/
theorem anodyne_ι₁ (X : SSet.{u}) :
    SSet.anodyneExtensions (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) :=
  anodyne_lift_id_const X 1

variable {F G : ℕ ⥤ SSet.{u}}

/-- A stage of the mapping telescope of `F`, retracting onto the stage of `F` and mapped to the
stage of `G`. -/
structure TelescopeStage (f : ∀ n, F.obj n ⟶ G.obj n) (n : ℕ) where
  /-- The stage of the telescope. -/
  obj : SSet.{u}
  /-- The last stage of `F` inside the telescope. -/
  incl : F.obj n ⟶ obj
  /-- The retraction. -/
  retr : obj ⟶ F.obj n
  /-- The extension of the map of the ladder. -/
  map : obj ⟶ G.obj n
  incl_retr : incl ≫ retr = 𝟙 _
  incl_map : incl ≫ map = f n
  anodyne : SSet.anodyneExtensions incl

/-- A homotopy between the two ways around a square of the ladder attaches a cylinder to a stage
of the telescope. -/
theorem TelescopeStage.exists_next {f : ∀ n, F.obj n ⟶ G.obj n} {n : ℕ} (S : TelescopeStage f n)
    (H : SSet.Homotopy (f n ≫ G.map (homOfLE n.le_succ))
      (F.map (homOfLE n.le_succ) ≫ f (n + 1))) :
    ∃ (T : TelescopeStage f (n + 1)) (s : S.obj ⟶ T.obj),
      s ≫ T.retr = S.retr ≫ F.map (homOfLE n.le_succ) ∧
        s ≫ T.map = S.map ≫ G.map (homOfLE n.le_succ) := by
  have hr : S.incl ≫ S.retr ≫ F.map (homOfLE n.le_succ) =
      (SSet.ι₀ ≫ pushout.inr (F.map (homOfLE n.le_succ)) SSet.ι₁) ≫
        pushout.desc (𝟙 _) (fst _ _ ≫ F.map (homOfLE n.le_succ))
          (by rw [Category.comp_id, SSet.ι₁_fst_assoc]) := by
    rw [reassoc_of% S.incl_retr, Category.assoc, pushout.inr_desc, SSet.ι₀_fst_assoc]
  have hg : S.incl ≫ S.map ≫ G.map (homOfLE n.le_succ) =
      (SSet.ι₀ ≫ pushout.inr (F.map (homOfLE n.le_succ)) SSet.ι₁) ≫
        pushout.desc (f (n + 1)) H.h H.h₁.symm := by
    rw [reassoc_of% S.incl_map, Category.assoc, pushout.inr_desc, H.h₀]
  refine ⟨⟨pushout S.incl (SSet.ι₀ ≫ pushout.inr (F.map (homOfLE n.le_succ)) SSet.ι₁),
    pushout.inl _ _ ≫ pushout.inr _ _, pushout.desc _ _ hr, pushout.desc _ _ hg, ?_, ?_, ?_⟩,
    pushout.inl _ _, pushout.inl_desc _ _ _, pushout.inl_desc _ _ _⟩
  · rw [Category.assoc, pushout.inr_desc, pushout.inl_desc]
  · rw [Category.assoc, pushout.inr_desc, pushout.inl_desc]
  · exact SSet.anodyneExtensions.comp_mem _ _
      (MorphismProperty.pushout_inl _ _ (anodyne_ι₁ _))
      (MorphismProperty.pushout_inr _ _ S.anodyne)

/-- Sequences joined by weak homotopy equivalences that commute with the maps of the sequences up
to homotopy have weakly homotopy equivalent colimits. -/
theorem exists_span_of_homotopy_ladder (f : ∀ n, F.obj n ⟶ G.obj n)
    (hf : ∀ n, IsWeakEquivalence (f n))
    (h : ∀ n, HomotopyClass.mk (f n ≫ G.map (homOfLE n.le_succ)) =
      HomotopyClass.mk (F.map (homOfLE n.le_succ) ≫ f (n + 1)))
    {c : Cocone F} (hc : IsColimit c) {d : Cocone G} (hd : IsColimit d) :
    ∃ (T S : SSet.{u}) (a : T ⟶ c.pt) (b : T ⟶ S) (e : d.pt ⟶ S),
      IsWeakEquivalence a ∧ IsWeakEquivalence b ∧ IsWeakEquivalence e := by
  obtain ⟨G', k, q, -, hk, hka, hq⟩ := exists_factorization_sequence
    ({ app := fun n => terminal.from (G.obj n)
       naturality := fun _ _ _ => terminalIsTerminal.hom_ext _ _ } :
      G ⟶ (Functor.const ℕ).obj (⊤_ _))
  have hG' : ∀ n, SSet.KanComplex (G'.obj n) := fun n =>
    (isFibrant_iff _).2
      ((terminalIsTerminal.hom_ext _ _ : q.app n = terminal.from (G'.obj n)) ▸ hq n)
  let f' : ∀ n, F.obj n ⟶ G'.obj n := fun n => f n ≫ k.app n
  have H : ∀ n, Nonempty (SSet.Homotopy (f' n ≫ G'.map (homOfLE n.le_succ))
      (F.map (homOfLE n.le_succ) ≫ f' (n + 1))) := fun n => by
    have := hG' (n + 1)
    refine nonempty_homotopy_of_mk_eq ?_
    simp only [f', Category.assoc, ← k.naturality]
    simpa only [Category.assoc] using HomotopyClass.mk_comp_congr_left (h n) (k.app (n + 1))
  choose next step hretr hmap using fun n (S : TelescopeStage f' n) =>
    S.exists_next (H n).some
  let stage : ∀ n, TelescopeStage f' n := fun n => Nat.rec ⟨F.obj 0, 𝟙 _, 𝟙 _, f' 0,
    Category.id_comp _, Category.id_comp _, SSet.anodyneExtensions.of_isIso _⟩ next n
  let s : ∀ n, (stage n).obj ⟶ (stage (n + 1)).obj := fun n => step n (stage n)
  let T : ℕ ⥤ SSet.{u} := Functor.ofSequence (X := fun n => (stage n).obj) s
  have hT : ∀ n, T.map (homOfLE n.le_succ) = s n := Functor.ofSequence_map_homOfLE_succ s
  let r : T ⟶ F := NatTrans.ofSequence (fun n => (stage n).retr) fun n =>
    (congrArg (· ≫ (stage (n + 1)).retr) (hT n)).trans (hretr n (stage n))
  let g : T ⟶ G' := NatTrans.ofSequence (fun n => (stage n).map) fun n =>
    (congrArg (· ≫ (stage (n + 1)).map) (hT n)).trans (hmap n (stage n))
  have hr : ∀ n, IsWeakEquivalence (r.app n) := fun n =>
    (IsWeakEquivalence.of_anodyneExtensions (stage n).anodyne).of_comp_left
      (by rw [show (stage n).incl ≫ r.app n = 𝟙 _ from (stage n).incl_retr]
          exact isWeakEquivalence_id _)
  have hg : ∀ n, IsWeakEquivalence (g.app n) := fun n =>
    (IsWeakEquivalence.of_anodyneExtensions (stage n).anodyne).of_comp_left
      (by rw [show (stage n).incl ≫ g.app n = f' n from (stage n).incl_map]
          exact (hf n).comp (IsWeakEquivalence.of_anodyneExtensions (hka n)))
  exact ⟨colimit T, colimit G', (colimit.isColimit T).desc ((Cocone.precompose r).obj c),
    colimMap g, hd.desc ((Cocone.precompose k).obj (colimit.cocone G')),
    isWeakEquivalence_of_isColimit r hr (colimit.isColimit T) hc _
      fun n => (colimit.isColimit T).fac _ n,
    isWeakEquivalence_of_isColimit g hg (colimit.isColimit T) (colimit.isColimit G') _
      fun n => ι_colimMap g n,
    IsWeakEquivalence.of_anodyneExtensions (hk.anodyne_of_isColimit hd (colimit.isColimit G') _
      fun n => hd.fac _ n)⟩

end CobordismProgram
