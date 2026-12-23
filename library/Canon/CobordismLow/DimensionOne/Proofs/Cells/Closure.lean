import Canon.CobordismLow.DimensionOne.Proofs.Cells.ClosureCell
import Canon.CobordismLow.DimensionOne.Proofs.Local.Corepresentable
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.Degrees

/-!
# Closing a class of families under adding components

If a class `W` of families has no family with at most one component outside a smaller class `V`,
and uniting the labels of a family with more components leads into either class only from inside
it, then `V` is local in `W`: a family with `R` components which turn in `K` slabs comes from
`(⟨R⟩, [K])`, whose boundary is local in it, one component for each label.

## Main results

* `CobordismLow.DimensionOne.Cells.isLocal_old_cellToLists`: the old part of a cell is local in
  it.
* `CobordismLow.DimensionOne.Cells.isLocal_closure`: the closure lemma.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

variable {K R : ℕ} {V W : FamilyClass}

/-- The inclusion of the first of a chain of classes in their union is local when all the steps
are. -/
theorem isLocal_homOfLE_of_classChain (P : ℕ → FamilyClass) (hP : ∀ n, P n ≤ P (n + 1))
    (h : ∀ n, IsLocal (Sub.homOfLE (FamilyClass.sub_mono (hP n)))) {Q : FamilyClass}
    (h₀ : P 0 ≤ Q) (hle : ∀ n, P n ≤ Q) (hQ : Q ≤ FamilyClass.iUnion P) :
    IsLocal (Sub.homOfLE (FamilyClass.sub_mono h₀)) := by
  let s : ℕ → Sub listsDiagram := fun n ↦ (P n).sub
  have hsQ : Sub.iUnion s ≤ Q.sub := fun _ _ z hz ↦ by
    obtain ⟨n, hn⟩ := hz
    exact FamilyClass.sub_mono (hle n) z hn
  have hQs : Q.sub ≤ Sub.iUnion s := fun _ _ z hz ↦ by
    obtain ⟨n, hn⟩ := hQ _ ((FamilyClass.mem_sub Q).1 hz)
    exact ⟨n, (FamilyClass.mem_sub (P n)).2 hn⟩
  have hu : IsIso (Sub.homOfLE hsQ) := ⟨Sub.homOfLE hQs, rfl, rfl⟩
  have h₁ := Sub.isLocal_of_chain s (fun n ↦ FamilyClass.sub_mono (hP n)) h
  have h₂ := h₁.comp (@isLocal_of_isIso _ _ _ _ hu)
  rw [Sub.homOfLE_comp] at h₂
  exact h₂

/-- Functors into the objects over an index agree when their objects and the underlying maps
do. -/
theorem functor_ext_left {A B C : Type*} [Category A] [Category B] [Category C] {T : B ⥤ C}
    {c : C} {z z' : A ⥤ CostructuredArrow T c} (h : ∀ i, z.obj i = z'.obj i)
    (h' : ∀ i j (f : i ⟶ j), HEq (z.map f).left (z'.map f).left) : z = z' := by
  rcases z with ⟨o, m, _, _⟩
  rcases z' with ⟨o', m', _, _⟩
  obtain rfl : o = o' := funext h
  congr
  funext i j f
  exact CostructuredArrow.ext _ _ (eq_of_heq (h' i j f))

/-- A string of choices of shapes, as a string of objects of the cell at its own index. -/
def stringObj {n : ℕ} (w : Fin (n + 1) ⥤ NewShapes V W K R) :
    Fin (n + 1) ⥤ CostructuredArrow (newShapesIndex V W K R) (Index.mk R K) :=
  w.toCostructuredArrow (newShapesIndex V W K R) (Index.mk R K)
    (fun i ↦ (newShapesIndex V W K R).map (w.map (homOfLE (Fin.le_last i)))) fun g ↦ by
      exact ((newShapesIndex V W K R).map_comp _ _).symm.trans (congrArg _
        ((w.map_comp _ _).symm.trans (congrArg w.map (Subsingleton.elim _ _))))

/-- Every string of objects of the cell is the image of one at the index, along the map out of its
last object. -/
theorem stringObj_proj_map {n : ℕ} {d : Index}
    (z : Fin (n + 1) ⥤ CostructuredArrow (newShapesIndex V W K R) d) :
    stringObj (z ⋙ CostructuredArrow.proj _ _) ⋙
      CostructuredArrow.map (cellIndex (z.obj (Fin.last n))) = z := by
  refine functor_ext_left (fun i ↦ ?_) fun _ _ _ ↦ HEq.rfl
  exact (congrArg CostructuredArrow.mk (CostructuredArrow.w
    (z.map (homOfLE (Fin.le_last i))))).trans (CostructuredArrow.eq_mk _).symm

/-- The old part of a cell is local in it: in each degree it is a disjoint union of copies of the
boundary of the index. -/
theorem isLocal_old_cellToLists (hR : 2 ≤ R)
    (hmergeV : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → V.Mem (F.pull φ OrderHom.id) → V.Mem F) :
    IsLocal (old (cellToLists V W K R) (below V W K R)).ι := by
  refine isLocal_of_degrees _ fun a ↦ ?_
  let X := cellDiagram V W K R ⋙ nerveFunctor
  let B := old (cellToLists V W K R) (below V W K R)
  let S : Sub (degree X a) :=
    Sub.ofMem (fun {d _} z ↦ B.Mem (d := d) (l := a) z) (fun _ _ h ↦ h)
      fun f _ _ h ↦ B.mem_app f h
  let g : degree B.toDiagram a ⟶ S.toDiagram := Sub.lift (degreeMap B.ι a) S fun z ↦ z.2
  have : IsIso g := isIso_of_bijective g fun d l ↦
    ⟨fun _ _ e ↦ Subtype.ext (congrArg Subtype.val e), fun z ↦ ⟨⟨z.1, z.2⟩, rfl⟩⟩
  refine (Sub.lift_ι (degreeMap B.ι a) S fun z ↦ z.2) ▸ (isLocal_of_isIso g).comp ?_
  let str : ∀ _ : Fin (a.unop.len + 1) ⥤ NewShapes V W K R, corep (Index.mk R K) ⟶ degree X a :=
    fun w ↦ Functor.whiskerRight
      (coyonedaEquiv.symm (stringObj w) :
        coyoneda.obj (op (Index.mk R K)) ⟶ X ⋙ (evaluation _ _).obj a) discrete
  -- the last object of a string at the index, moved along a map, is over that map
  have hlast : ∀ {d : Index} (w : Fin (a.unop.len + 1) ⥤ NewShapes V W K R)
      (u : Index.mk R K ⟶ d),
      (newShapesIndex V W K R).map (w.map (homOfLE (Fin.le_last (Fin.last _)))) ≫ u = u :=
    fun w u ↦ by
      rw [show homOfLE (Fin.le_last (Fin.last a.unop.len)) = 𝟙 _ from Subsingleton.elim _ _,
        w.map_id, CategoryTheory.Functor.map_id]
      exact Category.id_comp u
  have hbij : ∀ d l, Function.Bijective (((sigmaDesc str).app d).app l) := fun d l ↦ by
    let inv : (Fin (a.unop.len + 1) ⥤ CostructuredArrow (newShapesIndex V W K R) d) →
        Σ _ : Fin (a.unop.len + 1) ⥤ NewShapes V W K R, (Index.mk R K ⟶ d) :=
      fun z ↦ ⟨z ⋙ CostructuredArrow.proj _ _, cellIndex (z.obj (Fin.last _))⟩
    exact ⟨Function.LeftInverse.injective (g := inv) fun ⟨w, u⟩ ↦
        Sigma.ext rfl (heq_of_eq (hlast w u)),
      fun z ↦ ⟨inv z, stringObj_proj_map
        (show Fin (a.unop.len + 1) ⥤ CostructuredArrow (newShapesIndex V W K R) d from z)⟩⟩
  have : IsIso (sigmaDesc str) := isIso_of_bijective _ hbij
  refine isLocal_ι_of_preimage_iso (asIso (sigmaDesc str)) S (isLocal_ι_of_sigmaι _ fun w ↦ ?_)
  have e : Sub.preimage (sigmaι w) (Sub.preimage (sigmaDesc str) S) =
      part (boundary R K) := Sub.ext fun {d _} u ↦ by
    let z : Fin (a.unop.len + 1) ⥤ CostructuredArrow (newShapesIndex V W K R) d :=
      stringObj w ⋙ CostructuredArrow.map u
    change (below V W K R).Mem (cellFamily (z.obj 0)) ↔ face (d := d) u ∈ boundary R K
    rw [(below V W K R).mem_iff_of_hom (cellHom (z.map (homOfLE (Fin.zero_le (Fin.last _))))),
      mem_below_cellFamily_iff hR hmergeV]
    exact iff_of_eq (congrArg (fun u' ↦ face (d := d) u' ∈ boundary R K) (hlast w u))
  exact e ▸ isLocal_boundary (by omega) K

/-- Adding the families with given numbers of used slabs and components is local. -/
theorem isLocal_below_succ
    (hsmall : ∀ {m k : ℕ} (F : Family m k), W.Mem F → F.size ≤ 1 → V.Mem F)
    (hmergeV : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → V.Mem (F.pull φ OrderHom.id) → V.Mem F)
    (hmergeW : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → W.Mem (F.pull φ OrderHom.id) → W.Mem F) :
    IsLocal (Sub.homOfLE (FamilyClass.sub_mono (below_le_succ (V := V) (W := W) (K := K)
      (R := R)))) := by
  rcases lt_or_ge R 2 with hR | hR
  · refine FamilyClass.isLocal_homOfLE_of_le below_le_succ fun _ _ F hF ↦ ?_
    rcases mem_below.1 hF with hV | ⟨hW, h | ⟨h, h'⟩⟩
    · exact Or.inl hV
    · exact Or.inr ⟨hW, Or.inl h⟩
    · exact Or.inl (hsmall F hW (by omega))
  · exact isLocal_homOfLE_of_cell (η := cellToLists V W K R) below_le_succ
      (fun _ ↦ mem_below_cellFamily) (fun _ hF hF' ↦ exists_cellFamily_hom hR hmergeW hF hF')
      (fun _ _ hz hz' ↦ bijective_cellHom hR hmergeV hz hz')
      (isLocal_old_cellToLists hR hmergeV)

/-- The closure lemma: a class is local in a larger one which has no new family with at most one
component, when uniting the labels of more components leads into either class only from inside
it. -/
theorem isLocal_closure (h : V ≤ W)
    (hsmall : ∀ {m k : ℕ} (F : Family m k), W.Mem F → F.size ≤ 1 → V.Mem F)
    (hmergeV : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → V.Mem (F.pull φ OrderHom.id) → V.Mem F)
    (hmergeW : ∀ {m m' k : ℕ} (F : Family m k) (φ : Fin m → Option (Fin m')),
      2 ≤ F.size → (∀ i, φ i ≠ none) → W.Mem (F.pull φ OrderHom.id) → W.Mem F) :
    IsLocal (Sub.homOfLE (FamilyClass.sub_mono h)) := by
  have hW : ∀ K R, below V W K R ≤ W := fun K R _ _ F hF ↦ hF.elim (h F) And.left
  have hK : ∀ K, below V W K 0 ≤ below V W (K + 1) 0 := fun K _ _ F hF ↦
    hF.imp id fun ⟨hW, h⟩ ↦ ⟨hW, Or.inl (h.elim (·.trans (by omega)) (by omega))⟩
  have hslabs : ∀ K, IsLocal (Sub.homOfLE (FamilyClass.sub_mono (hK K))) := fun K ↦ by
    refine isLocal_homOfLE_of_classChain (below V W K) (fun R ↦ below_le_succ)
      (fun R ↦ isLocal_below_succ hsmall hmergeV hmergeW) (hK K) (fun R _ _ F hF ↦ ?_)
      fun _ _ F hF ↦ ?_
    · exact hF.imp id fun ⟨hW, h⟩ ↦ ⟨hW, Or.inl (by omega)⟩
    · rcases hF with hV | ⟨hW, hlt⟩
      · exact ⟨0, Or.inl hV⟩
      · exact ⟨F.size + 1, Or.inr ⟨hW, by omega⟩⟩
  have h₀ : V ≤ below V W 0 0 := fun _ _ _ hF ↦ Or.inl hF
  have h₀' : below V W 0 0 ≤ V := fun _ _ _ hF ↦ hF.elim id fun ⟨_, hl⟩ ↦ absurd hl (by omega)
  have htop : W ≤ FamilyClass.iUnion fun K ↦ below V W K 0 := fun _ _ F hF ↦
    ⟨F.usedSlabs.card + 1, Or.inr ⟨hF, Or.inl (Nat.lt_succ_self _)⟩⟩
  have hall := (FamilyClass.isLocal_homOfLE_of_le h₀ h₀').comp
    (isLocal_homOfLE_of_classChain (fun K ↦ below V W K 0) hK hslabs (hW 0 0) (fun K ↦ hW K 0)
      htop)
  rw [Sub.homOfLE_comp] at hall
  exact hall

end CobordismLow.DimensionOne.Cells
