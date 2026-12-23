import Canon.CobordismGeneral.Values.Proofs.LowerUnits.TargetUnits
import Canon.CobordismProgram.Chains.Proofs.Cuts
import Canon.CobordismProgram.Wall.Proofs.Values.CapAttach

/-!
# The two cancelling pairs among chains

A walk up, down and up again, and one up, down and up read the other way, have the shape of a
cancelling pair and of a mirrored one.  Their outer boxes are straight, their bottom and top empty,
and their corners the same, so that in every map out of the chains the cap is universal.

## Main definitions

* `CobordismProgram.Chains.pairCuts`, `mirrorCuts`: the two walks with their cuts.
* `CobordismProgram.Chains.pairMember`, `mirrorMember`: the configurations they give.

## Main results

* `CobordismProgram.Chains.mk_precomp_cornerMember_mem_capClasses`: the cap is universal.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne.Lists
open CobordismGeneral.Values (HasIdleEdge IsBirthMember IsMirroredMember degenerateBoxes
  mirrorRegion cornerShift pairFace_mem_mirror)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Chains

/-! ### Equal chains read at cuts -/

variable {q q' : Fin 2 → SimplexCategory} {p : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- Chains read are equal when their first sides and their crossings are. -/
theorem cutImage_eq_cutImage {F : CutChain q} {F' : CutChain q'} {g : op q ⟶ p} {g' : op q' ⟶ p}
    (h : IsOuterAt F g) (h' : IsOuterAt F' g')
    (h₀ : slabMap (levels (g.unop 1)) (F.obj ((g.unop 0).toOrderHom 0)).slab =
      slabMap (levels (g'.unop 1)) (F'.obj ((g'.unop 0).toOrderHom 0)).slab)
    (hval : ∀ i, pullSeq (levels (g.unop 1))
        (F.map (homOfLE ((g.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1 =
      pullSeq (levels (g'.unop 1))
        (F'.map (homOfLE ((g'.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1) :
    cutImage F g h = cutImage F' g' h' :=
  Chain.ext_of_val (congrArg (fun s ↦ decide (s = (p.unop 1).len + 1)) h₀) hval

/-- Elements read are equal when their labels, first sides and crossings are. -/
theorem cutElement_eq_cutElement {d : Local.Index 2} {F : CutChain q} {F' : CutChain q'}
    {u : Local.Index.mk 1 q ⟶ d} {u' : Local.Index.mk 1 q' ⟶ d}
    (hu : Local.face (d := d) u ∈ validFaces F) (hu' : Local.face (d := d) u' ∈ validFaces F')
    (hlab : labelMap u.1 (0 : Fin 1) = labelMap u'.1 (0 : Fin 1))
    (h₀ : slabMap (levels (u.2.unop 1)) (F.obj ((u.2.unop 0).toOrderHom 0)).slab =
      slabMap (levels (u'.2.unop 1)) (F'.obj ((u'.2.unop 0).toOrderHom 0)).slab)
    (hval : ∀ i, pullSeq (levels (u.2.unop 1))
        (F.map (homOfLE ((u.2.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1 =
      pullSeq (levels (u'.2.unop 1))
        (F'.map (homOfLE ((u'.2.unop 0).toOrderHom.monotone (Fin.zero_le i)))).1) :
    cutElement F u = cutElement F' u' := by
  rcases e : labelMap u.1 (0 : Fin 1) with _ | β
  · exact (cutElement_eq_none F e).trans (cutElement_eq_none F' (hlab ▸ e)).symm
  · have e' : labelMap u'.1 (0 : Fin 1) = some β := hlab ▸ e
    have h := isOuterAt_of_face_mem hu ((mem_labels_iff u).2 (by rw [e]; simp))
    have h' := isOuterAt_of_face_mem hu' ((mem_labels_iff u').2 (by rw [e']; simp))
    rw [cutElement_eq_some F e h, cutElement_eq_some F' e' h']
    exact congrArg (fun t ↦ some (β, t)) (cutImage_eq_cutImage h h' h₀ hval)

/-! ### The two walks -/

/-- The straight walk from one slab to another as a walk between cuts, read backwards. -/
def stretch (s t : ℕ) (hs : s ≤ 3) (ht : t ≤ 3) : (⟨t⟩ : Cut 2) ⟶ ⟨s⟩ :=
  ⟨expand 2 [s, t], by simpa [expand] using walk_straight (k := 2) () hs ht⟩

/-- Up, down and up again, cut at the two turns. -/
def pairCuts : CutChain Local.pairIndex :=
  ComposableArrows.mk₃ (stretch 1 3 (by decide) (by decide))
    (stretch 2 1 (by decide) (by decide)) (stretch 0 2 (by decide) (by decide))

/-- The same read the other way, cut at the two turns. -/
def mirrorCuts : CutChain Local.pairIndex :=
  ComposableArrows.mk₃ (stretch 2 0 (by decide) (by decide))
    (stretch 1 2 (by decide) (by decide)) (stretch 3 1 (by decide) (by decide))

/-- On the configuration the cuts of the pair are outer. -/
theorem pairRegion_le_validFaces : Local.pairRegion ≤ validFaces pairCuts := by
  rintro G ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ hl x hx
  have k₁ : ∀ b : Finset (Fin 3), ¬({1, 2} : Finset (Fin 3)) ⊆ b →
      ¬({0, 2} : Finset (Fin 3)) ⊆ b →
      (∀ v ∈ b, (v.rev : ℕ) < 1) ∨ ∀ v ∈ b, 1 ≤ (v.rev : ℕ) := by decide
  have k₂ : ∀ b : Finset (Fin 3), ¬({0, 1} : Finset (Fin 3)) ⊆ b →
      ¬({0, 2} : Finset (Fin 3)) ⊆ b →
      (∀ v ∈ b, (v.rev : ℕ) < 2) ∨ ∀ v ∈ b, 2 ≤ (v.rev : ℕ) := by decide
  fin_cases x
  · exact Or.inl fun v _ ↦ v.rev.isLt
  · exact k₁ _ (fun e ↦ h₃ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩)
      fun e ↦ h₄ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩
  · exact k₂ _ (fun e ↦ h₁ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩)
      fun e ↦ h₂ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩
  · exact Or.inr fun v _ ↦ Nat.zero_le _

/-- On the mirrored configuration the cuts read the other way are outer. -/
theorem mirrorRegion_le_validFaces : mirrorRegion ≤ validFaces mirrorCuts := by
  rintro G ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ hl x hx
  have k₁ : ∀ b : Finset (Fin 3), ¬({0, 1} : Finset (Fin 3)) ⊆ b →
      ¬({0, 2} : Finset (Fin 3)) ⊆ b →
      (∀ v ∈ b, (v.rev : ℕ) < 2) ∨ ∀ v ∈ b, 2 ≤ (v.rev : ℕ) := by decide
  have k₂ : ∀ b : Finset (Fin 3), ¬({1, 2} : Finset (Fin 3)) ⊆ b →
      ¬({0, 2} : Finset (Fin 3)) ⊆ b →
      (∀ v ∈ b, (v.rev : ℕ) < 1) ∨ ∀ v ∈ b, 1 ≤ (v.rev : ℕ) := by decide
  fin_cases x
  · exact Or.inr fun v _ ↦ Nat.zero_le _
  · exact k₁ _ (fun e ↦ h₁ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩)
      fun e ↦ h₂ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩
  · exact k₂ _ (fun e ↦ h₃ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩)
      fun e ↦ h₄ ⟨hl, Finset.singleton_subset_iff.2 hx, e⟩
  · exact Or.inl fun v _ ↦ v.rev.isLt

/-- The pair among chains. -/
def pairMember : (Local.part Local.pairRegion).toDiagram ⟶ chainsDiagram :=
  cutHom pairCuts pairRegion_le_validFaces

/-- The mirrored pair among chains. -/
def mirrorMember : (Local.part mirrorRegion).toDiagram ⟶ chainsDiagram :=
  cutHom mirrorCuts mirrorRegion_le_validFaces

/-! ### Their boxes and edges -/

variable {F : CutChain Local.pairIndex} {s : LowerSet (Local.Face 1 Local.pairIndex)}
  (hs : s ≤ validFaces F)

/-- A box whose crossings are those over one level is degenerate in the second direction. -/
theorem exists_degenerateBox_cutHom {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} (c : Fin 3)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 1)) (pairFace α β) ∈ s)
    (hc : Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) ∈ s)
    (h₀ : slabMap (levels β) (F.obj (α.toOrderHom 0)).slab =
      slabMap (levels (SimplexCategory.const ⦋1⦌ ⦋2⦌ c)) (F.obj (α.toOrderHom 0)).slab)
    (hval : ∀ i, pullSeq (levels β) (F.map (homOfLE (α.toOrderHom.monotone (Fin.zero_le i)))).1 =
      pullSeq (levels (SimplexCategory.const ⦋1⦌ ⦋2⦌ c))
        (F.map (homOfLE (α.toOrderHom.monotone (Fin.zero_le i)))).1) :
    ∃ z, SSet.π₀.mk (((cutHom F hs).app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
        ⟨pairFace α β, h⟩) =
      SSet.π₀.mk (((degenerateBoxes chainsDiagram).app (Local.Index.mk 1 (cellIndex 1 1))).app
        (op ⦋0⦌) z) := by
  let d₀ := (CobordismGeneral.Slices.forgetLast 1 ⋙ CobordismGeneral.Slices.appendLast 1).obj
    (Local.Index.mk 1 (cellIndex 1 1))
  let θ : d₀.2.unop ⟶ Local.pairIndex := fun i ↦ match i with
    | 0 => α
    | 1 => SimplexCategory.const ⦋0⦌ ⦋2⦌ c
  let u : Local.Index.mk 1 Local.pairIndex ⟶ d₀ := Prod.mkHom (𝟙 _) θ.op
  have hu : Local.face (d := d₀) u ∈ validFaces F := by
    have e : Local.face (d := d₀) u = Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
        (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) :=
      Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl
    exact e ▸ hs hc
  refine ⟨cutElement F u, congrArg SSet.π₀.mk ?_⟩
  let a := (CobordismGeneral.Slices.appendLastAdjunction 1).counit.app
    (Local.Index.mk 1 (cellIndex 1 1))
  change cutElement F (pairFace α β) = Element.pull a (cutElement F u)
  rw [← pull_cutElement F u hu a]
  exact cutElement_eq_cutElement (hs h) ((validFaces F).lower (Local.face_comp_le u a) hu) rfl h₀
    hval

/-- The value on an edge without crossings is degenerate. -/
theorem cutElement_idleEdge {α : ⦋1⦌ ⟶ ⦋3⦌} {c : Fin 3}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) ∈ validFaces F)
    (hx : Local.face (d := Local.Index.mk 1 (cellIndex 0 0))
      (pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌ (α.toOrderHom 0))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) ∈ validFaces F)
    (hval : ∀ i, pullSeq (levels (SimplexCategory.const ⦋0⦌ ⦋2⦌ c))
        (F.map (homOfLE (α.toOrderHom.monotone (Fin.zero_le i)))).1 = []) :
    cutElement F (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) =
      Element.pull (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))))
        (cutElement F (pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌ (α.toOrderHom 0))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ c))) := by
  rw [← pull_cutElement F _ hx]
  refine cutElement_eq_cutElement h ((validFaces F).lower (Local.face_comp_le _ _) hx) rfl rfl
    fun i ↦ (hval i).trans ?_
  exact (congrArg (pullSeq _) (congrArg Subtype.val
    ((congrArg F.map (Subsingleton.elim _ (𝟙 _))).trans (F.map_id _)))).symm

/-- An edge without crossings is idle. -/
theorem hasIdleEdge_cutHom {α : ⦋1⦌ ⟶ ⦋3⦌} {c : Fin 3}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
      (pairFace α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) ∈ s)
    (hx : Local.face (d := Local.Index.mk 1 (cellIndex 0 0))
      (pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌ (α.toOrderHom 0))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ c)) ∈ s)
    (hval : ∀ i, pullSeq (levels (SimplexCategory.const ⦋0⦌ ⦋2⦌ c))
        (F.map (homOfLE (α.toOrderHom.monotone (Fin.zero_le i)))).1 = []) :
    HasIdleEdge (cutHom F hs) α (SimplexCategory.const ⦋0⦌ ⦋2⦌ c) h :=
  ⟨_, congrArg SSet.π₀.mk (cutElement_idleEdge (hs h) (hs hx) hval)⟩

/-- **The pair is a birth member** with degenerate boxes. -/
theorem isBirthMember_pairMember : IsBirthMember pairMember (degenerateBoxes chainsDiagram) where
  left := exists_degenerateBox_cutHom _ 1 _ (pairFace_mem (by decide) (by decide)) (by decide)
    (by decide)
  right := exists_degenerateBox_cutHom _ 1 _ (pairFace_mem (by decide) (by decide)) (by decide)
    (by decide)
  long := exists_degenerateBox_cutHom _ 0 _ (pairFace_mem (by decide) (by decide)) (by decide)
    (by decide)
  bottom := hasIdleEdge_cutHom _ _ (pairFace_mem (by decide) (by decide)) (by decide)
  top := hasIdleEdge_cutHom _ _ (pairFace_mem (by decide) (by decide)) (by decide)

/-- **The walk read the other way is a mirrored member** with degenerate boxes. -/
theorem isMirroredMember_mirrorMember :
    IsMirroredMember mirrorMember (degenerateBoxes chainsDiagram) where
  right := exists_degenerateBox_cutHom _ 1 _ (pairFace_mem_mirror (by decide) (by decide))
    (by decide) (by decide)
  left := exists_degenerateBox_cutHom _ 1 _ (pairFace_mem_mirror (by decide) (by decide))
    (by decide) (by decide)
  long := exists_degenerateBox_cutHom _ 0 _ (pairFace_mem_mirror (by decide) (by decide))
    (by decide) (by decide)
  bottom := hasIdleEdge_cutHom _ _ (pairFace_mem_mirror (by decide) (by decide)) (by decide)
  top := hasIdleEdge_cutHom _ _ (pairFace_mem_mirror (by decide) (by decide)) (by decide)

/-! ### The common corner -/

/-- The corner of the pair among chains. -/
def cornerMember : (Local.part Local.pairCorner).toDiagram ⟶ chainsDiagram :=
  Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
    (Local.pairOld_le.trans Local.pairCell_le))) ≫ pairMember

/-- Over levels below the top one the two walks agree, cuts shifted. -/
theorem pullSeq_mirrorCuts {k : ℕ} {θ : Fin (k + 1) →o Fin 3} (hθ : ∀ j, 1 ≤ (θ j : ℕ))
    {a b : Fin 4} (ha : 1 ≤ a) (hab : a ≤ b) :
    pullSeq θ (mirrorCuts.map
        (homOfLE (CobordismGeneral.Values.shiftCuts.toOrderHom.monotone hab))).1 =
      pullSeq θ (pairCuts.map (homOfLE hab)).1 ∧
    slabMap θ (mirrorCuts.obj (CobordismGeneral.Values.shiftCuts.toOrderHom a)).slab =
      slabMap θ (pairCuts.obj a).slab := by
  have h₁ : slabMap θ 1 = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ ↦ not_lt.2 (hθ j))
  have key : ∀ {l l' : List (Crossing 2 Unit)} (P P' : List ℕ), l = expand 2 P → l' = expand 2 P' →
      (∀ x ∈ P, x ≤ 3) → (∀ x ∈ P', x ≤ 3) → P.map (slabMap θ) = P'.map (slabMap θ) →
      pullSeq θ l = pullSeq θ l' := by
    rintro l l' P P' rfl rfl hP hP' e
    rw [pullSeq_expand θ hP, pullSeq_expand θ hP', e]
  refine ⟨?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> first
      | exact absurd ha (by decide)
      | exact absurd hab (by decide)
      | rfl
      | exact key [2, 0] [2, 1] rfl rfl (by decide) (by decide) (by simp [h₁])
      | exact key [1, 2, 0] [0, 2, 1] rfl rfl (by decide) (by decide) (by simp [h₁])
      | exact key [1, 2] [0, 2] rfl rfl (by decide) (by decide) (by simp [h₁])
  · fin_cases a
    · exact absurd ha (by decide)
    · exact (slabMap_zero θ).trans h₁.symm
    · rfl
    · exact h₁.trans (slabMap_zero θ).symm

/-- The two walks have the same corner. -/
theorem cornerShift_mirrorMember : cornerShift ≫ mirrorMember = cornerMember := by
  ext d l ⟨z, hz⟩
  change Local.Index.mk 1 Local.pairIndex ⟶ d at z
  change cutElement mirrorCuts (CobordismGeneral.Values.shiftIndex ≫ z) = cutElement pairCuts z
  have hlab : labelMap (CobordismGeneral.Values.shiftIndex ≫ z).1 (0 : Fin 1) =
      labelMap z.1 (0 : Fin 1) :=
    congrArg (fun f ↦ labelMap f (0 : Fin 1)) (Category.id_comp z.1)
  have hθ : ∀ j, 1 ≤ (levels (z.2.unop 1) j : ℕ) := fun j ↦
    (by decide : ∀ v : Fin 3, v ∈ ({0, 1} : Finset (Fin 3)) → 1 ≤ (v.rev : ℕ)) _
      (hz.1.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hφ : ∀ i, (1 : Fin 4) ≤ (z.2.unop 0).toOrderHom i := fun i ↦
    (by decide : ∀ x : Fin 4, x ∈ ({1, 2, 3} : Finset (Fin 4)) → 1 ≤ x) _
      (hz.1.1 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact cutElement_eq_cutElement
    (mirrorRegion_le_validFaces (CobordismGeneral.Values.face_shiftIndex_comp_mem z hz))
    (pairRegion_le_validFaces ((Local.pairCorner_le_old.trans
      (Local.pairOld_le.trans Local.pairCell_le)) hz)) hlab
    (pullSeq_mirrorCuts hθ (hφ 0) le_rfl).2
    fun i ↦ (pullSeq_mirrorCuts hθ (hφ 0) ((z.2.unop 0).toOrderHom.monotone (Fin.zero_le i))).1

/-- **The cap of the pair is universal** in every map out of the chains. -/
theorem mk_precomp_cornerMember_mem_capClasses {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (f : chainsDiagram ⟶ Local.model C) :
    SSet.π₀.mk ((mapSpace.precomp cornerMember (Local.model C)).app (op ⦋0⦌) (mapSpace.ofHom f)) ∈
      Local.capClasses hC :=
  Walls.mk_precomp_mem_capClasses_of_mirrored hC hD
    (CobordismGeneral.Values.isConstantLast_forgetLast
      (CobordismGeneral.Slices.appendLast 1 ⋙ chainsDiagram))
    isBirthMember_pairMember isMirroredMember_mirrorMember
    (congrArg (fun t ↦ SSet.π₀.mk (mapSpace.ofHom t)) cornerShift_mirrorMember) f

end CobordismProgram.Chains

end
