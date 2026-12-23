import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Cartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Shape

/-!
# Restricting the triangle to rectangles

A rectangle in the plane with every second coordinate at most every first one lies in the
triangle, so the total simplicial space restricts to it, naturally in the rectangle and in the
simplex. An arrow of the total simplicial space is the fibre product of a horizontal edge and a
vertical one.

## Main definitions

* `FusionFieldTheory.Codiagonal.total C r`: the total simplicial space at one label.
* `FusionFieldTheory.Codiagonal.restrict`: restriction to a rectangle.

## Main results

* `FusionFieldTheory.Codiagonal.isPullback_edge`: the two sides of an arrow.
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Face Index part corep corepMap IsTarget model faceHom faceMap embFace
  topFace vertexMap vertexIndex Sub)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The multi-index with two given entries. -/
abbrev pairIndex (a b : SimplexCategory) : Fin 2 → SimplexCategory := ![a, b]

/-- The map of multi-indices with two given entries. -/
def pairHom {a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    pairIndex a b ⟶ pairIndex a' b'
  | 0 => f
  | 1 => g

/-- The map into a square with two given entries. -/
def planeHom {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) : pairIndex a b ⟶ plane n
  | 0 => f
  | 1 => g

/-- Maps with two entries compose entrywise. -/
theorem pairHom_comp {a b a' b' a'' b'' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    pairHom f g ≫ pairHom f' g' = pairHom (f ≫ f') (g ≫ g') := by
  funext i; fin_cases i <;> rfl

/-- The identity with two entries. -/
theorem pairHom_id (a b : SimplexCategory) : pairHom (𝟙 a) (𝟙 b) = 𝟙 (pairIndex a b) := by
  funext i; fin_cases i <;> rfl

/-- A map with two entries followed by one into a square. -/
theorem pairHom_planeHom {n a b a' b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (f' : a' ⟶ n) (g' : b' ⟶ n) :
    pairHom f g ≫ planeHom f' g' = planeHom (f ≫ f') (g ≫ g') := by
  funext i; fin_cases i <;> rfl

/-- The bisimplicial space of the replacement at one label. -/
abbrev levels (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    NUpleSimplicialSpace.{0} 2 :=
  (Functor.curry.obj (model C)).obj (r : SegalGamma)

/-- A level of the replacement at one label. -/
abbrev level (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) (a b : SimplexCategory) :
    SSet.{0} :=
  (levels C r).obj (op (pairIndex a b))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}

/-- The map of levels of a map with two entries. -/
def levMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) {a b a' b' : SimplexCategory}
    (f : a ⟶ a') (g : b ⟶ b') : level C r a' b' ⟶ level C r a b :=
  (levels C r).map (pairHom f g).op

/-- The maps of levels compose. -/
@[reassoc]
theorem levMap_comp {a b a' b' a'' b'' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    levMap C r f' g' ≫ levMap C r f g = levMap C r (f ≫ f') (g ≫ g') := by
  rw [levMap, levMap, levMap, ← Functor.map_comp, ← op_comp, pairHom_comp]

/-- Simplices as multi-indices with one entry. -/
def lineFunctor : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ ↦ 𝟭 SimplexCategory

/-- The index on the line of the first entry is the index. -/
def lineIso : 𝟭 (Fin 1 → SimplexCategory) ≅
    Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0 ⋙ lineFunctor :=
  NatIso.ofComponents (fun k ↦ Pi.isoMk fun i ↦ eqToIso (congrArg k (Subsingleton.elim i 0)))
    fun {k k'} u ↦ by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change u 0 ≫ 𝟙 (k' 0) = 𝟙 (k 0) ≫ u 0
      rw [Category.comp_id, Category.id_comp]

/-- The total simplicial space at one label. -/
abbrev total (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) : SimplicialObject SSet.{0} :=
  lineFunctor.op ⋙ (obj C).obj (r : SegalGamma)

/-- A rectangle lies in the triangle when every value of the second map is at most every value
of the first. -/
def IsBelow {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) : Prop :=
  ∀ x y, (g.toOrderHom x).val ≤ (f.toOrderHom y).val

/-- Being below is inherited by smaller rectangles. -/
theorem IsBelow.precomp {n a b a' b' : SimplexCategory} {f : a' ⟶ n} {g : b' ⟶ n}
    (h : IsBelow f g) (f' : a ⟶ a') (g' : b ⟶ b') : IsBelow (f' ≫ f) (g' ≫ g) :=
  fun _ _ ↦ h _ _

/-- Being below is preserved by maps of simplices. -/
theorem IsBelow.postcomp {n n' a b : SimplexCategory} {f : a ⟶ n} {g : b ⟶ n}
    (h : IsBelow f g) (φ : n ⟶ n') : IsBelow (f ≫ φ) (g ≫ φ) :=
  fun x y ↦ φ.toOrderHom.monotone (h x y)

/-- A rectangle on the first row is below. -/
theorem isBelow_const_zero {n : ℕ} {a : SimplexCategory} (f : a ⟶ ⦋n⦌) (b : SimplexCategory) :
    IsBelow f (b.const ⦋n⦌ 0) :=
  fun _ _ ↦ Nat.zero_le _

/-- A rectangle on the last column is below. -/
theorem isBelow_const_last {n : ℕ} {b : SimplexCategory} (g : b ⟶ ⦋n⦌) (a : SimplexCategory) :
    IsBelow (a.const ⦋n⦌ (Fin.last n)) g :=
  fun _ _ ↦ Fin.le_last _

/-- A rectangle in the triangle on a point is below. -/
theorem isBelow_point {a b : SimplexCategory} (f : a ⟶ ⦋0⦌) (g : b ⟶ ⦋0⦌) : IsBelow f g :=
  fun _ _ ↦ le_of_eq (congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _))

/-- The map of a rectangle into the triangle. -/
def boxLift (r : ℕ) {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    corep (Index.mk r (pairIndex a b)) ⟶ (part (triangle r n)).toDiagram :=
  Sub.lift (corepMap (vertexIndex r (planeHom f g))) (part (triangle r n)) fun {d _} _ ↦
    (mem_triangle_iff (d := d) _).2 fun _ _ ↦ h _ _

/-- Restriction of the total simplicial space to a rectangle. -/
def restrict (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) {n a b : SimplexCategory}
    (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) : (total C r).obj (op n) ⟶ level C r a b :=
  Canon.mapSpace.precomp (boxLift r f g h) (model C) ≫
    (CobordismLow.Local.evalModel C (Index.mk r (pairIndex a b))).hom

/-- Restriction does not depend on how the rectangle is written. -/
theorem restrict_congr {n a b : SimplexCategory} {f f' : a ⟶ n} {g g' : b ⟶ n}
    (hf : f = f') (hg : g = g') (h : IsBelow f g) :
    restrict C r f g h = restrict C r f' g' (hf ▸ hg ▸ h) := by
  subst hf hg; rfl

/-- The index in the line of a label and a simplex. -/
abbrev lineIndex (r : ℕ) (n : SimplexCategory) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
  ((r : SegalGamma), op (lineFunctor.obj n))

/-- The map in the line of a map of simplices. -/
def lineMap (r : ℕ) {n n' : SimplexCategory} (φ : n ⟶ n') : lineIndex r n' ⟶ lineIndex r n :=
  (𝟙 (lineIndex r n').1, (lineFunctor.map φ).op)

/-- The map of triangles of a map of simplices. -/
def triangleMap (r : ℕ) {n n' : SimplexCategory} (φ : n ⟶ n') :
    (part (triangle r n)).toDiagram ⟶ (part (triangle r n')).toDiagram :=
  shapeMap (lineMap r φ)

/-- The maps of the total simplicial space. -/
theorem total_map {n n' : SimplexCategory} (φ : n ⟶ n') :
    (total C r).map φ.op = Canon.mapSpace.precomp (triangleMap r φ) (model C) := by
  refine (Functor.comp_map _ _ _).trans ?_
  rfl

/-- The inclusion of a rectangle in the square. -/
theorem boxLift_ι {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    boxLift r f g h ≫ (part (triangle r n)).ι = corepMap (vertexIndex r (planeHom f g)) :=
  rfl

/-- A map of triangles in the squares. -/
theorem triangleMap_ι {n n' : SimplexCategory} (φ : n ⟶ n') :
    triangleMap r φ ≫ (part (triangle r n')).ι =
      (part (triangle r n)).ι ≫ corepMap (vertexIndex r fun _ ↦ φ) :=
  rfl

/-- The inclusion of a rectangle followed by that of a smaller one. -/
theorem corepMap_boxLift {n a b a' b' : SimplexCategory} (f' : a' ⟶ n) (g' : b' ⟶ n)
    (h : IsBelow f' g') (f : a ⟶ a') (g : b ⟶ b') :
    corepMap (vertexIndex r (pairHom f g)) ≫ boxLift r f' g' h =
      boxLift r (f ≫ f') (g ≫ g') (h.precomp f g) := by
  refine (cancel_mono (part (triangle r n)).ι).1 ((Category.assoc _ _ _).trans ?_)
  rw [boxLift_ι f' g' h, boxLift_ι, CobordismLow.Local.corepMap_comp,
    CobordismLow.Local.vertexIndex_comp, pairHom_planeHom]

/-- The inclusion of a rectangle followed by a map of triangles. -/
theorem boxLift_triangleMap {n n' a b : SimplexCategory} (φ : n ⟶ n') (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    boxLift r f g h ≫ triangleMap r φ = boxLift r (f ≫ φ) (g ≫ φ) (h.postcomp φ) := by
  refine (cancel_mono (part (triangle r n')).ι).1 ((Category.assoc _ _ _).trans ?_)
  rw [triangleMap_ι φ, boxLift_ι]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [boxLift_ι f g h, CobordismLow.Local.corepMap_comp, CobordismLow.Local.vertexIndex_comp]
  congr 2
  funext i; fin_cases i <;> rfl

/-- Restriction is natural in the rectangle. -/
@[reassoc]
theorem restrict_levMap {n a b a' b' : SimplexCategory} (f' : a' ⟶ n) (g' : b' ⟶ n)
    (h : IsBelow f' g') (f : a ⟶ a') (g : b ⟶ b') :
    restrict C r f' g' h ≫ levMap C r f g =
      restrict C r (f ≫ f') (g ≫ g') (h.precomp f g) :=
  (Category.assoc _ _ _).trans <| (congrArg (Canon.mapSpace.precomp (boxLift r f' g' h) _ ≫ ·)
    (CobordismLow.Local.precomp_evalModel (vertexIndex r (pairHom f g))).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ (CobordismLow.Local.evalModel C _).hom) <|
      (Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (fun u ↦ Canon.mapSpace.precomp u (model C)) (corepMap_boxLift f' g' h f g))

/-- Restriction is natural in the simplex. -/
@[reassoc]
theorem map_restrict {n n' a b : SimplexCategory} (φ : n ⟶ n') (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (total C r).map φ.op ≫ restrict C r f g h =
      restrict C r (f ≫ φ) (g ≫ φ) (h.postcomp φ) :=
  (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ (CobordismLow.Local.evalModel C _).hom) <|
    Eq.trans (congrArg (· ≫ Canon.mapSpace.precomp (boxLift r f g h) (model C))
      (total_map φ)) <| (Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (fun u ↦ Canon.mapSpace.precomp u (model C)) (boxLift_triangleMap φ f g h))

/-- The levels of the replacement of a target are Kan complexes. -/
theorem kanComplex_level (hC : IsTarget C) (d : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((levels C r).obj d) :=
  have := CobordismLow.Local.kanComplex_mapSpace_model hC (corep ((r : SegalGamma), d))
  Canon.kanComplex_of_iso (CobordismLow.Local.evalModel C ((r : SegalGamma), d))

/-- The face maps of the total simplicial space of a target are Kan fibrations. -/
theorem fibration_total_δ (hC : IsTarget C) {n : ℕ} (k : Fin (n + 2)) :
    Fibration ((total C r).δ k) := by
  obtain ⟨s, hs⟩ : ∃ s : ⦋n + 1⦌ ⟶ ⦋n⦌, SimplexCategory.δ k ≫ s = 𝟙 _ := by
    cases k using Fin.cases with
    | zero => exact ⟨SimplexCategory.σ 0, SimplexCategory.δ_comp_σ_self' Fin.castSucc_zero.symm⟩
    | succ j => exact ⟨SimplexCategory.σ j, SimplexCategory.δ_comp_σ_succ⟩
  have hvu : lineMap r s ≫ lineMap r (SimplexCategory.δ k) = 𝟙 (lineIndex r ⦋n⦌) :=
    Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj
      (funext fun _ ↦ hs))
  have : IsSplitMono (triangleMap r (SimplexCategory.δ k)) :=
    ⟨⟨⟨triangleMap r s, (shapeMap_comp _ _).symm.trans
      ((congrArg shapeMap hvu).trans (shapeMap_id _))⟩⟩⟩
  rw [SimplicialObject.δ, total_map]
  exact CobordismLow.Local.fibration_precomp_model (triangleMap r (SimplexCategory.δ k)) hC

/-- The embedding of the horizontal edge of the triangle. -/
def bottomVertices : ∀ i, Fin ((pairIndex ⦋1⦌ ⦋0⦌ i).len + 1) ↪o Fin ((plane ⦋1⦌ i).len + 1)
  | 0 => (OrderIso.refl _).toOrderEmbedding
  | 1 => oneVertex (n := 1) 0

/-- The embedding of the vertical edge of the triangle. -/
def sideVertices : ∀ i, Fin ((pairIndex ⦋0⦌ ⦋1⦌ i).len + 1) ↪o Fin ((plane ⦋1⦌ i).len + 1)
  | 0 => oneVertex (n := 1) 1
  | 1 => (OrderIso.refl _).toOrderEmbedding

/-- The embedding of the common point in the vertical edge. -/
def cornerVertices :
    ∀ i, Fin ((pairIndex ⦋0⦌ ⦋0⦌ i).len + 1) ↪o Fin ((pairIndex ⦋0⦌ ⦋1⦌ i).len + 1)
  | 0 => oneVertex (n := 0) 0
  | 1 => oneVertex (n := 1) 0

/-- The horizontal edge of an arrow. -/
abbrev horEdge (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    (total C r) _⦋1⦌ ⟶ level C r ⦋1⦌ ⦋0⦌ :=
  restrict C r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (isBelow_const_zero _ _)

/-- The vertical edge of an arrow. -/
abbrev verEdge (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    (total C r) _⦋1⦌ ⟶ level C r ⦋0⦌ ⦋1⦌ :=
  restrict C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_const_last _ _)

/-- An arrow of the total simplicial space is a horizontal edge and a vertical edge starting at
its end. -/
theorem isPullback_edge (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    IsPullback (horEdge C r) (verEdge C r)
      (levMap C r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌))
      (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) := by
  let id' := Function.Embedding.refl (Fin r)
  let bot : LowerSet (Face r (plane ⦋1⦌)) :=
    ⟨{G | G ∈ triangle r ⦋1⦌ ∧ ∀ x ∈ G.1 1, x.val = 0}, fun _ _ hle h ↦
      ⟨(triangle r ⦋1⦌).lower hle h.1, fun x hx ↦ h.2 x (hle.1 1 hx)⟩⟩
  have hbot : bot ≤ triangle r ⦋1⦌ := fun _ h ↦ h.1
  let φ := faceMap sideVertices id'
  let V := part bot
  let W := part (triangle r ⦋1⦌)
  have hφ : ∀ {d : Index 2} {l} (z : ((corep (Index.mk r (pairIndex ⦋0⦌ ⦋1⦌))).obj d).obj l),
      W.Mem ((φ.app d).app l z) := fun {d _} z ↦ by
    refine (congrArg (· ∈ triangle r ⦋1⦌)
      (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mpr fun x _ y hy ↦ ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hy
    exact Nat.lt_succ_iff.1 x.isLt
  let j := Sub.lift (faceMap bottomVertices id') V fun {d _} z ↦ by
    refine (congrArg (· ∈ bot) (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mpr ?_
    have h0 : ∀ x ∈ (embFace bottomVertices id' (CobordismLow.Local.face (d := d) z)).1 1,
        x.val = 0 := fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      rfl
    exact ⟨fun x hx y _ ↦ (h0 x hx).trans_le (Nat.zero_le _), h0⟩
  have : IsIso j := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
    fun {d _} z hz ↦ CobordismLow.Local.exists_faceHom_comp (d := d) _ id'
      ((le_embFace_top_iff _ _).2 fun i x hx ↦ by
        fin_cases i
        · exact ⟨x, rfl⟩
        · exact ⟨(0 : Fin 1), Fin.ext (hz.2 x hx).symm⟩)
  let o := Sub.lift (faceMap cornerVertices id') (Sub.preimage φ V) fun {d _} z ↦ by
    refine (congrArg (· ∈ bot) (CobordismLow.Local.face_faceHom_comp (d := d) _ id' _)).mpr ?_
    have h0 : ∀ x ∈ (embFace sideVertices id' (CobordismLow.Local.face (d := d)
        ((faceMap cornerVertices id').app d |>.app _ z))).1 1, x.val = 0 := fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
      rw [show (CobordismLow.Local.face (d := d)
        ((faceMap cornerVertices id').app d |>.app _ z)).1 = _ from
        congrArg Prod.fst (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)] at hb
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hb
      rfl
    exact ⟨fun x hx y _ ↦ (h0 x hx).trans_le (Nat.zero_le _), h0⟩
  have : IsIso o := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
    fun {d _} z hz ↦ CobordismLow.Local.exists_faceHom_comp (d := d) _ id' <| by
      refine (le_embFace_top_iff _ _).2 fun i x hx ↦ ?_
      have h : ∀ y ∈ (embFace sideVertices id' (CobordismLow.Local.face (d := d) z)).1 1,
          y.val = 0 :=
        (show bot.carrier _ from (congrArg (· ∈ bot)
          (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mp hz).2
      fin_cases i
      · exact ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩
      · exact ⟨(0 : Fin 1), Fin.ext (h _ (Finset.mem_map_of_mem _ hx)).symm⟩
  have sq := Sub.isPushout_attach φ (CobordismLow.Local.part_mono hbot) hφ
    (fun {d _} z hz ↦ by
      by_cases h : ∀ x ∈ (CobordismLow.Local.face (d := d) z).1 1, x.val = 0
      · exact Or.inl ⟨hz, h⟩
      push Not at h
      obtain ⟨x, hx, hx0⟩ := h
      refine Or.inr (CobordismLow.Local.exists_faceHom_comp (d := d) _ id'
        ((le_embFace_top_iff _ _).2 fun i y hy ↦ ?_))
      fin_cases i
      · refine ⟨(0 : Fin 1), Fin.ext ?_⟩
        have := hz x hx y hy
        have hy2 : y.val < 2 := y.isLt
        change 1 = y.val
        omega
      · exact ⟨y, rfl⟩)
    (fun {d _} _ _ _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
  let Z := model C
  have e : ∀ {k' k : Fin 2 → SimplexCategory} (v : ∀ i, Fin ((k' i).len + 1) ↪o Fin ((k i).len + 1))
      (g : k' ⟶ k), (∀ i x, (g i).toOrderHom x = v i x) →
      faceMap v id' = corepMap (vertexIndex r g) := fun v g h ↦
    congrArg corepMap (CobordismLow.Local.faceHom_refl v g h)
  have eb := e bottomVertices (planeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    fun i x ↦ by fin_cases i <;> rfl
  have es := e sideVertices (planeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌))
    fun i x ↦ by fin_cases i <;> rfl
  have ec := e cornerVertices (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    fun i x ↦ by
      fin_cases i
      · exact Subsingleton.elim (α := Fin 1) _ _
      · rfl
  have hs : Sub.lift φ W hφ =
      boxLift r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
        (isBelow_const_last _ _) := by
    rw [← cancel_mono W.ι]
    exact es
  have hb : j ≫ Sub.homOfLE (CobordismLow.Local.part_mono hbot) =
      boxLift r (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (isBelow_const_zero _ _) := by
    rw [← cancel_mono W.ι]
    exact eb
  have hj : o ≫ Sub.lift ((Sub.preimage φ V).ι ≫ φ) V (fun z ↦ z.2) =
      corepMap (vertexIndex r (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌))) ≫ j := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc]
    change faceMap cornerVertices id' ≫ faceMap sideVertices id' =
      _ ≫ faceMap bottomVertices id'
    rw [ec, eb, es, CobordismLow.Local.corepMap_comp, CobordismLow.Local.corepMap_comp,
      CobordismLow.Local.vertexIndex_comp, CobordismLow.Local.vertexIndex_comp]
    refine congrArg (fun g ↦ corepMap (vertexIndex r g)) (funext fun i ↦ ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y ↦ ?_))
    fin_cases i <;> rfl
  have ho : o ≫ (Sub.preimage φ V).ι =
      corepMap (vertexIndex r (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) := ec
  have : IsIso (Canon.mapSpace.precomp j Z) := ⟨Canon.mapSpace.precomp (inv j) Z, by
    rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id], by
    rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  have : IsIso (Canon.mapSpace.precomp o Z) := ⟨Canon.mapSpace.precomp (inv o) Z, by
    rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id], by
    rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  let ev := CobordismLow.Local.evalModel C
  refine (Canon.mapSpace.isPullback_precomp sq Z).of_iso (Iso.refl _)
    (asIso (Canon.mapSpace.precomp j Z) ≪≫ ev _) (ev _)
    (asIso (Canon.mapSpace.precomp o Z) ≪≫ ev _) ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ (Category.id_comp _).symm
    rw [Iso.trans_hom, asIso_hom, ← Category.assoc, ← Canon.mapSpace.precomp_comp, hb]
    rfl
  · refine Eq.trans ?_ (Category.id_comp _).symm
    rw [hs]
    rfl
  · rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom, ← Category.assoc,
      ← Canon.mapSpace.precomp_comp, hj, Canon.mapSpace.precomp_comp, Category.assoc,
      CobordismLow.Local.precomp_evalModel, Category.assoc]
    rfl
  · rw [Iso.trans_hom, asIso_hom, ← Category.assoc, ← Canon.mapSpace.precomp_comp, ho,
      CobordismLow.Local.precomp_evalModel]
    rfl

/-- The triangle on a point is the whole square. -/
theorem isIso_restrict_zero (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ) :
    IsIso (restrict C r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)) := by
  let h : plane ⦋0⦌ ⟶ pairIndex ⦋0⦌ ⦋0⦌ := fun i ↦ match i with | 0 => 𝟙 _ | 1 => 𝟙 _
  let b := boxLift r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)
  let b' : (part (triangle r ⦋0⦌)).toDiagram ⟶ corep (Index.mk r (pairIndex ⦋0⦌ ⦋0⦌)) :=
    (part (triangle r ⦋0⦌)).ι ≫ corepMap (vertexIndex r h)
  have hid : ∀ k : Fin 2 → SimplexCategory,
      corepMap (vertexIndex r (𝟙 k)) = 𝟙 (corep (Index.mk r k)) := fun k ↦ by
    rw [show vertexIndex r (𝟙 k) = 𝟙 (Index.mk r k) from rfl]
    ext d l z
    exact Category.id_comp (z : Index.mk r k ⟶ d)
  have h1 : b ≫ b' = 𝟙 _ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [boxLift_ι, CobordismLow.Local.corepMap_comp, CobordismLow.Local.vertexIndex_comp,
      show planeHom (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) ≫ h = 𝟙 _ by funext i; fin_cases i <;> rfl, hid]
  have h2 : b' ≫ b = 𝟙 _ := by
    refine (cancel_mono (part (triangle r ⦋0⦌)).ι).1 ((Category.assoc _ _ _).trans ?_)
    rw [boxLift_ι]
    refine (Category.assoc _ _ _).trans ?_
    rw [CobordismLow.Local.corepMap_comp, CobordismLow.Local.vertexIndex_comp,
      show h ≫ planeHom (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) = 𝟙 _ by funext i; fin_cases i <;> rfl, hid]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have : IsIso (Canon.mapSpace.precomp b (model C)) := ⟨Canon.mapSpace.precomp b' (model C), by
    rw [← Canon.mapSpace.precomp_comp, h2, Canon.mapSpace.precomp_id], by
    rw [← Canon.mapSpace.precomp_comp, h1, Canon.mapSpace.precomp_id]⟩
  exact IsIso.comp_isIso' this inferInstance

end FusionFieldTheory.Codiagonal
