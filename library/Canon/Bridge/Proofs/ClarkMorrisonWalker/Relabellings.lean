/-
Relabelled surfaces as composites with relabelling cylinders.
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Interchange
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.CobordismCategory

/-!
# Relabellings and composition

A surface relabelled at both ends is the composite of the cylinder of the first relabelling, the
surface and the cylinder of the second.

## Main results

* `Canon.ClarkMorrisonWalker.Relabelling.symm`;
* `Canon.ClarkMorrisonWalker.DisorientedSurface.mk_relabel`;
* `Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_refl_relabel`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum ComponentData CategoryTheory

variable {S T U S' T' : DisorientedSmoothing}

namespace Relabelling

/-- The inverse relabelling. -/
protected def symm (α : Relabelling S S') : Relabelling S' S where
  circle := α.circle.symm
  mark := α.mark.symm
  isSink_mark m := by rw [← α.isSink_mark, Equiv.apply_symm_apply]
  interval_mark x := by
    obtain ⟨m, b⟩ := x
    obtain ⟨m, rfl⟩ := α.mark.surjective m
    simp [α.interval_mark (m, b)]
    exact Prod.ext (α.mark.symm_apply_apply _).symm rfl

/-- Two relabellings, one after the other. -/
protected def trans (α : Relabelling S S') {S'' : DisorientedSmoothing}
    (α' : Relabelling S' S'') : Relabelling S S'' where
  circle := α.circle.trans α'.circle
  mark := α.mark.trans α'.mark
  isSink_mark m := (α'.isSink_mark _).trans (α.isSink_mark m)
  interval_mark x := by
    simp [α'.interval_mark (α.mark x.1, x.2), α.interval_mark x, Prod.map]

/-- Relabellings of two diagrams, side by side. -/
def disjointUnion (α : Relabelling S S') (β : Relabelling T T') :
    Relabelling (DisorientedSmoothing.disjointUnion S T)
      (DisorientedSmoothing.disjointUnion S' T') where
  circle := α.circle.sumCongr β.circle
  mark := α.mark.sumCongr β.mark
  isSink_mark := by rintro (m | m) <;> [exact α.isSink_mark m; exact β.isSink_mark m]
  interval_mark := by
    rintro ⟨m | m, b⟩
    · simp [α.interval_mark (m, b), Prod.map]
    · simp [β.interval_mark (m, b), Prod.map]

end Relabelling

namespace DisorientedSurface

/-- Relabelling both ends, in one go or one after the other. -/
theorem isHomeomorphic_relabel_relabel (Y : DisorientedSurface S T) (α : Relabelling S S')
    (β : Relabelling T T') {S'' T'' : DisorientedSmoothing} (α' : Relabelling S' S'')
    (β' : Relabelling T' T'') :
    ((Y.relabel α β).relabel α' β').IsHomeomorphic (Y.relabel (α.trans α') (β.trans β')) := by
  refine ⟨Equiv.refl _, by rintro (m | m) <;> rfl, ?_⟩
  show (Multiset.map _ (Multiset.map _ _)).map _ = Multiset.map _ _
  refine ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).trans
    (Multiset.map_congr rfl fun p _ => ?_)
  refine ((congrArg (fun q => ComponentData.map _ q) (ComponentData.map_map _ _ p)).trans
    (ComponentData.map_map _ _ p)).trans ?_
  exact congrArg (fun k => ComponentData.map k p)
    (funext fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl)

/-- Relabelling by relabellings that move nothing. -/
theorem isHomeomorphic_relabel_of_eq (Y : DisorientedSurface S T) (α : Relabelling S S)
    (β : Relabelling T T) (h₁ : ∀ c, α.circle c = c) (h₂ : ∀ m, α.mark m = m)
    (h₃ : ∀ c, β.circle c = c) (h₄ : ∀ m, β.mark m = m) : (Y.relabel α β).IsHomeomorphic Y := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · rintro (m | m)
    · exact congrArg (fun m => Y.seamOf (inl m)) ((Equiv.symm_apply_eq _).2 (h₂ m).symm)
    · exact congrArg (fun m => Y.seamOf (inr m)) ((Equiv.symm_apply_eq _).2 (h₄ m).symm)
  · show (Multiset.map _ _).map _ = Y.regions
    refine ((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => ?_)).trans
      (Multiset.map_id' _)
    refine (ComponentData.map_map _ _ p).trans ?_
    refine Eq.trans ?_ (ComponentData.map_id p)
    congr 1
    funext x
    rcases x with x | x | ⟨x, i⟩
    · exact congrArg inl (h₁ x)
    · exact congrArg (fun c => inr (inl c)) (h₃ x)
    · rfl

/-- Relabelling back undoes a relabelling. -/
theorem isHomeomorphic_relabel_symm (Y : DisorientedSurface S T) (α : Relabelling S S')
    (β : Relabelling T T') : ((Y.relabel α β).relabel α.symm β.symm).IsHomeomorphic Y :=
  (isHomeomorphic_relabel_relabel Y α β α.symm β.symm).trans
    (isHomeomorphic_relabel_of_eq Y _ _ (fun c => α.circle.symm_apply_apply c)
      (fun m => α.mark.symm_apply_apply m) (fun c => β.circle.symm_apply_apply c)
      fun m => β.mark.symm_apply_apply m)

/-- Relabelling the lower end may be done after stacking. -/
theorem isHomeomorphic_relabel_stack (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (α : Relabelling S S') :
    ((f.relabel α (Relabelling.refl T)).stack g).IsHomeomorphic
      ((f.stack g).relabel α (Relabelling.refl U)) := by
  classical
  refine ⟨Equiv.refl _, by rintro (m | m) <;> rfl, ?_⟩
  let Ψ : f.StackAtom g → (f.relabel α (Relabelling.refl T)).StackAtom g :=
    Sum.map α.circle id
  have hΨ : Function.Injective Ψ := α.circle.injective.sumMap Function.injective_id
  have hp : stackPieces (f.relabel α (Relabelling.refl T)) g =
      (stackPieces f g).map (ComponentData.map Ψ) := by
    show (f.regions.map _).map _ + g.regions.map _ = (_ + _ : Multiset (ComponentData _)).map _
    refine Eq.trans ?_ (Multiset.map_add _ _ _).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (map_map_congr fun p => ?_).trans (map_map_congr fun p => rfl).symm
      exact map_map_eq fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl
    · refine Eq.trans (Multiset.map_congr rfl fun p _ => ?_) (map_map_congr fun p => rfl).symm
      exact (congrArg (fun k => ComponentData.map k p)
        (funext fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl)).trans
            (ComponentData.map_map _ _ p).symm
  show (stackedRegions _ _).map _ = (stackedRegions f g).map _
  simp only [stackedRegions, hp, amalgamate_map hΨ]
  refine (congrArg (Multiset.map _) (map_map_congr fun Q => rfl)).trans
    ((map_map_congr fun Q => ?_).trans (map_map_congr fun Q => rfl).symm)
  refine ((congrArg (fun k => ComponentData.map k _)
    (show renameSeams (Equiv.refl _) = id from funext fun x => by
      rcases x with x | x | x <;> rfl)).trans (ComponentData.map_id _)).trans
    (map_comap_of_pullback (h := Ψ) _ (fun x => by rcases x with x | x | x <;> rfl) ?_ Q).symm
  rintro (c | c | c | ⟨z, i⟩) (x | x | ⟨w, j⟩) h
  all_goals change Sum.map α.circle id _ = _ at h
  all_goals simp only [outerAtom, Sum.map_inl, Sum.map_inr, id_eq] at h
  all_goals cases h
  · exact ⟨inl c, rfl, rfl⟩
  · exact ⟨inr (inl c), rfl, rfl⟩
  · exact ⟨inr (inr (z, i)), rfl, rfl⟩

/-- The cylinder of a relabelling of the lower end. -/
def lowerCylinder (α : Relabelling S S') : DottedDisorientedCobordism S' S :=
  DottedDisorientedCobordism.mk ((DisorientedSurface.refl S).relabel α (Relabelling.refl S))

/-- The cylinder of a relabelling of the upper end. -/
def upperCylinder (β : Relabelling T T') : DottedDisorientedCobordism T T' :=
  DottedDisorientedCobordism.mk ((DisorientedSurface.refl T).relabel (Relabelling.refl T) β)

/-- A relabelled surface is a composite with cylinders. -/
theorem mk_relabel (Y : DisorientedSurface S T) (α : Relabelling S S') (β : Relabelling T T') :
    DottedDisorientedCobordism.mk (Y.relabel α β) =
        ((lowerCylinder α).comp (DottedDisorientedCobordism.mk Y)).comp (upperCylinder β) := by
  refine Quotient.sound (IsHomeomorphic.symm ?_)
  refine (isHomeomorphic_stack_relabel _ _ β).trans (((isHomeomorphic_stack_refl _).trans
    ((isHomeomorphic_relabel_stack _ Y α).trans
      ((isHomeomorphic_refl_stack Y).relabel _ _))).relabel _ _ |>.trans ?_)
  refine (isHomeomorphic_relabel_relabel _ _ _ _ _).trans ⟨Equiv.refl _, ?_, ?_⟩
  · rintro (m | m) <;> rfl
  · show (Multiset.map _ _).map _ = Multiset.map _ _
    refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => ?_)
    refine (ComponentData.map_map _ _ p).trans ?_
    exact congrArg (fun k => ComponentData.map k p)
      (funext fun x => by rcases x with x | x | ⟨x, i⟩ <;> rfl)

/-- A product relabelled alike at both ends is a product. -/
theorem isHomeomorphic_refl_relabel (α : Relabelling S S') :
    ((DisorientedSurface.refl S).relabel α α).IsHomeomorphic (DisorientedSurface.refl S') := by
  classical
  refine ⟨α.mark, by rintro (m | m) <;> exact α.mark.apply_symm_apply m, ?_⟩
  show ((productRegions S).map _).map _ = productRegions S'
  unfold productRegions
  refine ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).trans ?_
  set φ : SurfaceAtom S S S.Mark → SurfaceAtom S' S' S'.Mark :=
    Sum.map α.circle (Sum.map α.circle (Prod.map α.mark id)) with hφ
  have hφi : Function.Injective φ := α.circle.injective.sumMap
    (α.circle.injective.sumMap (α.mark.injective.prodMap Function.injective_id))
  have h₁ : ∀ B : Finset (SurfaceAtom S S S.Mark),
      (((⟨B, 0, 0⟩ : ComponentData _).map (Sum.map α.circle (Sum.map α.circle id))).map
        (renameSeams α.mark)) = ⟨B.image φ, 0, 0⟩ := fun B => by
    rw [ComponentData.map_map]
    refine ComponentData.ext (congrArg (fun k => B.image k) (funext fun x => ?_)) rfl rfl
    rcases x with x | x | x <;> rfl
  refine (Multiset.map_congr rfl fun B _ => (h₁ B)).trans ?_
  refine (Multiset.map_map (fun B => (⟨B, 0, 0⟩ :
    ComponentData (SurfaceAtom S' S' S'.Mark))) (fun B => Finset.image φ B) _).symm.trans ?_
  rw [← Finset.image_val_of_injOn fun B _ B' _ h => Finset.image_injective hφi h]
  congr 2
  ext B
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨Sum.map α.circle (Prod.map α.mark id) a, ?_⟩
    rcases a with c | x
    · simp [hφ]
    · simp [hφ]
      rw [show Prod.map α.mark id x = (α.mark x.1, x.2) from rfl, α.interval_mark x]
  · rintro ⟨a, rfl⟩
    refine ⟨_, ⟨Sum.map α.circle.symm (Prod.map α.mark.symm id) a, rfl⟩, ?_⟩
    rcases a with c | ⟨m, b⟩
    · simp [hφ]
    · obtain ⟨m, rfl⟩ := α.mark.surjective m
      simp [hφ, α.interval_mark (m, b)]

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
