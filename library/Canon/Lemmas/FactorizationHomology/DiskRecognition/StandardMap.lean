/-
Maps of the oriented discs with given values at the standard maps.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.StandardReadings
import Canon.Lemmas.PrOperad.Reading.Copy
import Canon.Lemmas.PrOperad.Reading.Strict

/-!
# Maps of the discs with the standard values

* `DiskFrame.StandardMap`: a map of the oriented discs, equivalent to the given one, whose values
  at the standard embeddings of planes are the morphisms of families that the tensor product and
  the unit give; `nonempty_standardMap`.
* `StandardMap.map_composite`, `StandardMap.map_isotopy`: its values at the 2-simplices of a
  composite and of an isotopy.
-/

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory

noncomputable section

namespace FactorizationHomology.DiskRecognition.DiskFrame

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k] {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
  {A : CategoryTheory.Pr.{w, w, w+1} k} (F : DiskFrame D A)

/-- The frames of at most three planes. -/
def frames (i : Fin 4) : Frame D :=
  match i with
  | 0 => emptyFrame F.isOperadic
  | 1 => F.plane.frame
  | 2 => F.frame₂
  | 3 => F.frame₃

theorem isAligned_frames (i : Fin 4) : (F.frames i).IsAligned := by
  fin_cases i
  exacts [F.isOperadic.isAligned_frame _ _, F.isOperadic.isAligned_member _,
    F.isOperadic.isAligned_frame _ _, F.isOperadic.isAligned_frame _ _]

theorem frames_card (i : Fin 4) : (F.frames i).pt.1.1 = i := by
  fin_cases i <;> rfl

/-- The numbers of planes before the standard maps. -/
def source : Fin 7 → Fin 4 := ![0, 2, 3, 3, 1, 1, 2]

/-- The numbers of planes after the standard maps. -/
def target : Fin 7 → Fin 4 := ![1, 1, 2, 2, 2, 2, 2]

/-- The readings of the standard maps. -/
def readings (j : Fin 7) : F.frames (source j) ⟶ F.frames (target j) :=
  match j with
  | 0 => F.unitReading
  | 1 => F.product.reading
  | 2 => F.mulLeftReading.copy F.mulLeftReading_hom F.mulLeftReading_read
  | 3 => F.mulRightReading.copy F.mulRightReading_hom F.mulRightReading_read
  | 4 => F.unitLeftReading.copy F.unitLeftReading_hom F.unitLeftReading_read
  | 5 => F.unitRightReading.copy F.unitRightReading_hom F.unitRightReading_read
  | 6 => F.swapReading.copy F.swapReading_hom F.swapReading_read

/-- The numbers of planes and the planes into which the first two go. -/
def code (x : Σ X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false), X ⟶ Y) : ℕ × ℕ × Option ℕ × Option ℕ :=
  (x.1.1, x.2.1.1,
    if h : 0 < x.1.1 then (OperadicNerve.Fam.Hom.index x.2.2 ⟨0, h⟩).map Fin.val else none,
    if h : 1 < x.1.1 then (OperadicNerve.Fam.Hom.index x.2.2 ⟨1, h⟩).map Fin.val else none)

/-- The codes of the standard maps. -/
def codes : Fin 7 → ℕ × ℕ × Option ℕ × Option ℕ :=
  ![(0, 1, none, none), (2, 1, some 0, some 0), (3, 2, some 0, some 0), (3, 2, some 0, some 1),
    (1, 2, some 1, none), (1, 2, some 0, none), (2, 2, some 1, some 0)]

theorem code_readings (j : Fin 7) :
    code ⟨(F.frames (source j)).pt.1, (F.frames (target j)).pt.1, (F.readings j).hom⟩ =
      codes j := by
  fin_cases j <;> rfl

theorem readings_injective : Function.Injective fun j =>
    (⟨(F.frames (source j)).pt.1, (F.frames (target j)).pt.1, (F.readings j).hom⟩ :
      Σ X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
        (Surface.continuous_comp.{w + 1} false), X ⟶ Y) := fun i j h =>
  (by decide : ∀ i j, codes i = codes j → i = j) i j
    ((F.code_readings i).symm.trans ((congrArg code h).trans (F.code_readings j)))

theorem readings_ne_id (j : Fin 7) (X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) :
    (⟨(F.frames (source j)).pt.1, (F.frames (target j)).pt.1, (F.readings j).hom⟩ :
      Σ X Y : OperadicNerve.Fam (Surface.forget.{w + 1} false)
        (Surface.continuous_comp.{w + 1} false), X ⟶ Y) ≠ ⟨X, X, 𝟙 X⟩ := fun h => by
  have h' := (F.code_readings j).symm.trans (congrArg code h)
  have e := (by decide : ∀ j, (codes j).1 = (codes j).2.1 → (codes j).2.2.1 = some 1) j
    ((congrArg Prod.fst h').trans (congrArg (fun c => c.2.1) h').symm)
  replace e := (congrArg (fun c => c.2.2.1) h').symm.trans e
  unfold code at e
  dsimp only at e
  split_ifs at e with h₀
  exact Nat.zero_ne_one (Option.some.inj e)

/-- A map of the discs with the standard values. -/
structure StandardMap where
  /-- The map. -/
  map : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k
  equiv : AreNaturallyEquivalentOver (PrOp.proj k) D.toHom map
  /-- The value at a morphism. -/
  value : ∀ {i i' : Fin 4} (_ : (F.frames i).pt.1 ⟶ (F.frames i').pt.1),
    (F.frames i).fam ⟶ (F.frames i').fam
  /-- The correspondence with the value of the data. -/
  iso : ∀ {i i' : Fin 4} (f : (F.frames i).pt.1 ⟶ (F.frames i').pt.1),
    (F.frames i).lift ≫ value f ⟶ readHom D f ≫ (F.frames i').lift
  readings_eq : ∀ j, (⟨(F.readings j).hom, value (F.readings j).hom, iso (F.readings j).hom⟩ :
    F.frames (source j) ⟶ F.frames (target j)) = F.readings j
  id_eq : ∀ i, (⟨𝟙 (F.frames i).pt.1, value (𝟙 _), iso (𝟙 _)⟩ : F.frames i ⟶ F.frames i) =
    𝟙 (F.frames i)
  map_edge : ∀ {i i' : Fin 4} (f : (F.frames i).pt.1 ⟶ (F.frames i').pt.1),
    map.app (op ⦋1⦌) (partEdge (P := fullPart IsDiskFamily.{w}) f).edge = PrOp.edge (value f)
  map_triangle : ∀ {i i' i'' : Fin 4} (f : (F.frames i).pt.1 ⟶ (F.frames i').pt.1)
    (g : (F.frames i').pt.1 ⟶ (F.frames i'').pt.1) (e : (F.frames i).pt.1 ⟶ (F.frames i'').pt.1)
    (γ : Path e (f ≫ g)),
    map.app (op ⦋2⦌) (partTriangle (P := fullPart IsDiskFamily.{w}) f g γ).simplex =
      PrOp.triangle (value f) (value g)
        (Frame.cell (⟨e, value e, iso e⟩ : F.frames i ⟶ F.frames i'')
          ((⟨f, value f, iso f⟩ : F.frames i ⟶ F.frames i') ≫
            (⟨g, value g, iso g⟩ : F.frames i' ⟶ F.frames i'')) γ)

theorem nonempty_standardMap : Nonempty F.StandardMap := by
  obtain ⟨𝔹, m, c, h₁, h₂, h₃, h₄, h₅⟩ := exists_strict (P := fullPart IsDiskFamily.{w})
    Function.injective_id F.frames
    (fun i j h => Fin.ext ((F.frames_card i).symm.trans
      ((congrArg (fun X : {X : OperadicNerve.Fam _ _ // IsDiskFamily X} => X.1.1) h).trans
        (F.frames_card j))))
    (fun i => (F.isAligned_frames i).exists_map_eq) source target F.readings F.readings_injective
    F.readings_ne_id
  exact ⟨⟨𝔹, h₁, m, c, h₂, h₃, h₄, h₅⟩⟩

namespace StandardMap

variable {F} (𝔹 : F.StandardMap)

/-- The reading of the value at a morphism. -/
def read {i i' : Fin 4} (f : (F.frames i).pt.1 ⟶ (F.frames i').pt.1) :
    F.frames i ⟶ F.frames i' :=
  ⟨f, 𝔹.value f, 𝔹.iso f⟩

theorem read_readings (j : Fin 7) {f : (F.frames (source j)).pt.1 ⟶ (F.frames (target j)).pt.1}
    (hf : (F.readings j).hom = f) : 𝔹.read f = F.readings j := by
  subst hf
  exact 𝔹.readings_eq j

theorem read_eq_id (i : Fin 4) {f : (F.frames i).pt.1 ⟶ (F.frames i).pt.1} (hf : 𝟙 _ = f) :
    𝔹.read f = 𝟙 (F.frames i) := by
  subst hf
  exact 𝔹.id_eq i

/-- The value at the 2-simplex of a composite. -/
theorem map_composite {i i' i'' : Fin 4} {f : (F.frames i).pt.1 ⟶ (F.frames i').pt.1}
    {g : (F.frames i').pt.1 ⟶ (F.frames i'').pt.1} {e : (F.frames i).pt.1 ⟶ (F.frames i'').pt.1}
    (γ : Path e (f ≫ g)) {r : F.frames i ⟶ F.frames i'} {s : F.frames i' ⟶ F.frames i''}
    (hr : 𝔹.read f = r) (hs : 𝔹.read g = s) (γ' : Path e (r ≫ s).hom) (hγ : ∀ t, γ t = γ' t) :
    𝔹.map.app (op ⦋2⦌) (partTriangle (P := fullPart IsDiskFamily.{w}) f g γ).simplex =
      PrOp.triangle r.read s.read (Frame.cell (𝔹.read e) (r ≫ s) γ') :=
  (𝔹.map_triangle f g e γ).trans (Frame.triangle_cell_congr (r := 𝔹.read f) (s := 𝔹.read g)
    (t := 𝔹.read e) hr hs rfl γ γ' hγ)

/-- The value at the 2-simplex of an isotopy. -/
theorem map_isotopy {i i' : Fin 4} {f g : (F.frames i).pt.1 ⟶ (F.frames i').pt.1}
    {e : (F.frames i').pt.1 ⟶ (F.frames i').pt.1} (he : 𝟙 _ = e) (γ : Path f (g ≫ e))
    {r s : F.frames i ⟶ F.frames i'} (hr : 𝔹.read f = r) (hs : 𝔹.read g = s)
    (γ' : Path r.hom s.hom) (hγ : ∀ t, γ t = γ' t) :
    𝔹.map.app (op ⦋2⦌) (partTriangle (P := fullPart IsDiskFamily.{w}) g e γ).simplex =
      PrOp.homotopy (Frame.cell r s γ') := by
  subst hr hs
  exact (𝔹.map_triangle g e f γ).trans (Frame.triangle_cell_id (r := 𝔹.read g) (t := 𝔹.read f)
    (s := 𝔹.read e) (𝔹.read_eq_id i' he) γ γ' hγ)

end StandardMap

end FactorizationHomology.DiskRecognition.DiskFrame

end
