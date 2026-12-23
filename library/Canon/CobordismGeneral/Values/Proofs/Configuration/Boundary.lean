import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubePair
import Canon.CobordismGeneral.Values.Proofs.Configuration.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairExtension
import Canon.CobordismGeneral.Values.Proofs.Targets.Corner

/-!
# The configuration of a pair with the boundary of the cube

In `j + 2` directions the old data of a cancelling pair are those of two directions times the cube
of the first `j`, together with the configuration at the ends of the cube; the same for the long
box.  As an extension in two directions holds in every complete target, it holds relative to the
ends.  The products with the cube are identified with the sets of faces of the longer index.

## Main definitions

* `CobordismGeneral.Values.consInto t`: an edge times a part, in the maps out of the longer index.
* `CobordismGeneral.Values.cubeAll t`: the cube times a part is the part of the faces over it.
* `CobordismGeneral.Values.cubeSide`: the cube times `s` among the faces over `t` which are over
  `s` or miss an end of the cube.
* `CobordismGeneral.Values.boundaryUnitClasses`: old data with a unit on the cube times the old
  data.

## Main results

* `CobordismGeneral.Values.extendsOver_cubeWith`: an extension in two directions holds relative to
  the boundary of the cube.
* `CobordismGeneral.Values.extendsOver_pair_boundary`: **unique extension over a step relative to
  the boundary of the cube.**
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismLow
open CobordismGeneral.Generation (prefixIndex cubeFaces cubeWith cubeWith_le cubeWith_mono
  cubePairIndex cubeOld cubeLong cubeRegion cubeOld_le_long cubeLong_le)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- Preimages of natural classes along a map are natural. -/
theorem IsNaturalClass.preimage {m : ℕ} {X Y : Local.Diagram m}
    {T : ∀ Z : Local.Diagram m, Set (SSet.π₀ (mapSpace X Z))} (hT : IsNaturalClass T)
    (u : X ⟶ Y) :
    IsNaturalClass fun Z ↦ SSet.mapπ₀ (mapSpace.precomp u Z) ⁻¹' T Z := by
  intro Z Z' φ hF hc hF' hc' c hmem
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  have h := hT φ hF hc hF' hc' _ hmem
  simp only [Set.mem_preimage, SSet.mapπ₀_mk] at h ⊢
  exact h

variable {N r : ℕ} {k : Fin N → SimplexCategory}

/-- An edge times the maps out of an index is the maps out of the longer index. -/
def consMap (r : ℕ) (k : Fin N → SimplexCategory) :
    (extrude (.mk 1) N).obj (Local.corep (Local.Index.mk r k)) ⟶
      Local.corep (Local.Index.mk r ((consIndex (.mk 1) N).obj k)) where
  app d :=
    { app := fun l ↦ ↾fun z ↦
        ((z.2.1, Quiver.Hom.op (Fin.cases z.1 fun i ↦ z.2.2.unop i)) :
          Local.Index.mk r ((consIndex (.mk 1) N).obj k) ⟶ d)
      naturality := fun _ _ _ ↦ rfl }
  naturality d d' a := by
    ext l z
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    induction i using Fin.cases <;> rfl

/-- An edge times a part, in the maps out of the longer index. -/
def consInto (t : LowerSet (Local.Face r k)) :
    (extrude (.mk 1) N).obj (Local.part t).toDiagram ⟶
      Local.corep (Local.Index.mk r ((consIndex (.mk 1) N).obj k)) :=
  (extrude (.mk 1) N).map (Local.part t).ι ≫ consMap r k

/-- An edge times a part is determined by its map out of the longer index. -/
theorem consInto_injective (t : LowerSet (Local.Face r k)) {d : Local.Index (N + 1)}
    {l : SimplexCategoryᵒᵖ} : Function.Injective (((consInto t).app d).app l) := fun z z' e ↦ by
  refine Prod.ext (congrFun (congrArg (fun f ↦ f.2.unop) e) 0 :) (Subtype.ext (Prod.ext
    (congrArg Prod.fst e :) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  exact (congrFun (congrArg (fun f ↦ f.2.unop) e) i.succ :)

/-- Every map out of the longer index with tail in `t` comes from the edge times the part. -/
theorem exists_consInto_eq (t : LowerSet (Local.Face r k)) {d : Local.Index (N + 1)}
    {l : SimplexCategoryᵒᵖ} (y : Local.Index.mk r ((consIndex (.mk 1) N).obj k) ⟶ d)
    (hy : (((fun i ↦ (Local.face y).1 i.succ), (Local.face y).2) : Local.Face r k) ∈ t) :
    ∃ z, ((consInto t).app d).app l z = y :=
  ⟨((y.2.unop 0 : d.2.unop 0 ⟶ SimplexCategory.mk 1),
    ⟨(y.1, Quiver.Hom.op fun i ↦ y.2.unop i.succ), hy⟩),
    Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ by induction i using Fin.cases <;> rfl))⟩

/-! ### One more direction -/

section Edge

variable {p : Fin 2 → SimplexCategory} (j : ℕ) (t s : LowerSet (Local.Face r p))

/-- An edge times the faces over `t` are those one direction up. -/
def consPart :
    (extrude (.mk 1) (j + 2)).obj (Local.part (cubeFaces j t)).toDiagram ⟶
      (Local.part (cubeFaces (j + 1) t)).toDiagram :=
  Local.Sub.lift (consInto (cubeFaces j t)) _ fun z ↦ z.2.2

instance isIso_consPart : IsIso (consPart j t) := by
  refine Local.Sub.isIso_lift (consInto (cubeFaces j t)) (Local.part (cubeFaces (j + 1) t))
    (fun z ↦ z.2.2) ?_ ?_
  · intro d l
    exact consInto_injective (cubeFaces j t)
  · exact fun {d l} y hy ↦ exists_consInto_eq (cubeFaces j t) (l := l) (d := d) y hy

/-- An edge times the relative faces, among those one direction up. -/
def edgeSideWith :
    (extrude (.mk 1) (j + 2)).obj (Local.part (cubeWith j t s)).toDiagram ⟶
      (Local.part (cubeWith (j + 1) t s)).toDiagram :=
  Local.Sub.lift (consInto (cubeWith j t s)) _ fun z ↦ ⟨z.2.2.1, z.2.2.2.imp_right Or.inr⟩

/-- The relative faces among all faces over `t`. -/
abbrev innerPart : Local.Sub (Local.part (cubeFaces j t)).toDiagram :=
  Local.Sub.preimage (Local.part (cubeFaces j t)).ι (Local.part (cubeWith j t s))

/-- The corner over the relative faces lands in those one direction up. -/
theorem mem_cubeWith_of_edgeCorner {d : Local.Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (z : ((edgeCorner (innerPart j t s)).toDiagram.obj d).obj l) :
    (Local.part (cubeWith (j + 1) t s)).Mem
      ((((edgeCorner (innerPart j t s)).ι ≫ consInto (cubeFaces j t)).app d).app l z) := by
  refine ⟨z.1.2.2, ?_⟩
  rcases z.2 with ⟨x, hx⟩ | hs
  · refine Or.inr (Or.inl fun ⟨h0, h1⟩ ↦ ?_)
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h0
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h1
    exact absurd ((hu.symm.trans ((hx u).trans (hx v).symm)).trans hv)
      (by decide : (0 : Fin 2) ≠ 1)
  · exact hs.2.imp_right Or.inr

/-- The corner over the relative faces, among those one direction up. -/
def cornerPart : (edgeCorner (innerPart j t s)).toDiagram ⟶
    (Local.part (cubeWith (j + 1) t s)).toDiagram :=
  Local.Sub.lift ((edgeCorner (innerPart j t s)).ι ≫ consInto (cubeFaces j t)) _
    (mem_cubeWith_of_edgeCorner j t s)

instance isIso_cornerPart : IsIso (cornerPart j t s) := by
  refine Local.Sub.isIso_lift _ _ (mem_cubeWith_of_edgeCorner j t s) ?_ ?_
  · exact fun {_ _} _ _ e ↦ Subtype.ext (consInto_injective (cubeFaces j t) e)
  intro d l y hy
  obtain ⟨z, rfl⟩ := exists_consInto_eq (cubeFaces j t) (l := l) (d := d) y hy.1
  refine ⟨⟨z, ?_⟩, rfl⟩
  rcases hy.2 with h | h | h
  · exact Or.inr ⟨hy.1, Or.inl h⟩
  · obtain ⟨x, hx⟩ : ∃ x : Fin 2, ∀ u, SimplexCategory.Hom.toOrderHom z.1 u ≠ x := by
      by_contra hno
      push Not at hno
      exact h ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, (hno 0).choose_spec⟩,
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, (hno 1).choose_spec⟩⟩
    exact Or.inl ⟨1 - x, fun u ↦
      (by decide : ∀ a b : Fin 2, a ≠ b → a = 1 - b) _ x (hx u)⟩
  · exact Or.inr ⟨hy.1, Or.inr h⟩

/-- The classes read on the edge times the relative faces, one direction up. -/
def edgeWithClasses
    (T : ∀ Z : Local.Diagram (j + 2),
      Set (SSet.π₀ (mapSpace (Local.part (cubeWith j t s)).toDiagram Z)))
    (Z : Local.Diagram (j + 3)) :
    Set (SSet.π₀ (mapSpace (Local.part (cubeWith (j + 1) t s)).toDiagram Z)) :=
  SSet.mapπ₀ (mapSpace.precomp (edgeSideWith j t s) Z) ⁻¹' extrudeClasses (.mk 1) T Z

/-- **Extension relative to the ends of one more direction.** -/
theorem extendsOver_cubeWith_succ
    {T : ∀ Z : Local.Diagram (j + 2),
      Set (SSet.π₀ (mapSpace (Local.part (cubeWith j t s)).toDiagram Z))}
    (hT : IsNaturalClass T)
    (h : ∀ C, IsSymmetricMonoidalComplete C → Local.ExtendsOver C (T (Local.model C))
      (Local.Sub.homOfLE (Local.part_mono (cubeWith_le j t s))))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C) :
    Local.ExtendsOver C (edgeWithClasses j t s T (Local.model C))
      (Local.Sub.homOfLE (Local.part_mono (cubeWith_le (j + 1) t s))) := by
  let u : (Local.part (cubeWith j t s)).toDiagram ⟶ (innerPart j t s).toDiagram :=
    Local.Sub.lift (Local.Sub.homOfLE (Local.part_mono (cubeWith_le j t s))) _ fun z ↦ z.2
  have : IsIso u := Local.Sub.isIso_lift _ _ _
    (fun {_ _} _ _ e ↦ Subtype.ext (congrArg Subtype.val e :))
    fun z hz ↦ ⟨⟨z.1, hz⟩, rfl⟩
  have h' : ∀ C, IsSymmetricMonoidalComplete C → Local.ExtendsOver C
      (SSet.mapπ₀ (mapSpace.precomp u (Local.model C)) ⁻¹' T (Local.model C))
      (innerPart j t s).ι := fun C hC ↦
    Local.ExtendsOver.of_square (Local.isTarget_of_isSymmetricMonoidalComplete hC)
      (p := u) (q := 𝟙 _) (Category.comp_id _) (Local.isLocal_of_isIso _)
      (Local.isLocal_of_isIso _) (h C hC)
  have hC' := Local.isTarget_of_isSymmetricMonoidalComplete hC
  refine (Local.ExtendsOver.of_square hC' (p := cornerPart j t s) (q := consPart j t)
    ((cancel_mono (Local.part (cubeFaces (j + 1) t)).ι).1 rfl) (Local.isLocal_of_isIso _)
      (Local.isLocal_of_isIso _) (extendsOver_edgeCorner (hT.preimage u) h' hC)).mono ?_
  intro c hc
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [edgeWithClasses, Local.mk_mem_classesOver, cornerClasses, extrudeClasses,
    Set.mem_preimage, SSet.mapπ₀_mk] at hc ⊢
  exact hc

end Edge

/-! ### The cube -/

variable {t : LowerSet (Local.Face 1 Local.pairIndex)}

/-- The cube times a part is the part of the faces over it. -/
def cubeAll (t : LowerSet (Local.Face 1 Local.pairIndex)) :
    (j : ℕ) → (cubePart j t ⟶ (Local.part (cubeFaces j t)).toDiagram)
  | 0 => 𝟙 _
  | j + 1 => (extrude (.mk 1) (j + 2)).map (cubeAll t j) ≫ consPart j t

instance isIso_cubeAll (j : ℕ) : IsIso (cubeAll t j) := by
  induction j with
  | zero => exact inferInstanceAs (IsIso (𝟙 _))
  | succ j ih =>
    exact inferInstanceAs (IsIso ((extrude (.mk 1) (j + 2)).map (cubeAll t j) ≫ consPart j t))

/-- The cube times `s`, among the relative faces. -/
def cubeSide {s : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t) :
    (j : ℕ) → (cubePart j s ⟶ (Local.part (cubeWith j t s)).toDiagram)
  | 0 => Local.Sub.homOfLE (Local.part_mono fun _ h ↦ ⟨hst h, Or.inl h⟩)
  | j + 1 => (extrude (.mk 1) (j + 2)).map (cubeSide hst j) ≫ edgeSideWith j t s

/-- The cubes over parts are natural. -/
theorem cubeSide_comp {s s' : LowerSet (Local.Face 1 Local.pairIndex)} (h : s ≤ s')
    (hst : s' ≤ t) : ∀ j, cubePartMap j h ≫ cubeSide hst j =
      cubeSide (h.trans hst) j ≫ Local.Sub.homOfLE (Local.part_mono (cubeWith_mono j h))
  | 0 => rfl
  | j + 1 => by
    change (extrude (.mk 1) (j + 2)).map (cubePartMap j h) ≫
      (extrude (.mk 1) (j + 2)).map (cubeSide hst j) ≫ edgeSideWith j t s' = _
    rw [← Functor.map_comp_assoc, cubeSide_comp h hst j, Functor.map_comp, Category.assoc]
    exact (congrArg (_ ≫ ·) ((cancel_mono (Local.part (cubeWith (j + 1) t s')).ι).1 rfl :
      _ = edgeSideWith j t s ≫ Local.Sub.homOfLE (Local.part_mono (cubeWith_mono (j + 1) h)))).trans
      (Category.assoc _ _ _).symm

/-- Among all faces over `t`, the cube times `s` is that part of the cube times `t`. -/
theorem cubeSide_cubeAll {s : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t) :
    ∀ j, cubeSide hst j ≫ Local.Sub.homOfLE (Local.part_mono (cubeWith_le j t s)) =
      cubePartMap j hst ≫ cubeAll t j
  | 0 => rfl
  | j + 1 => by
    change ((extrude (.mk 1) (j + 2)).map (cubeSide hst j) ≫ edgeSideWith j t s) ≫ _ =
      (extrude (.mk 1) (j + 2)).map (cubePartMap j hst) ≫
        (extrude (.mk 1) (j + 2)).map (cubeAll t j) ≫ consPart j t
    rw [← Functor.map_comp_assoc, ← cubeSide_cubeAll hst j, Functor.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) ((cancel_mono (Local.part (cubeFaces (j + 1) t)).ι).1 rfl)

/-- Classes in two directions, on the relative faces. -/
def cubeClasses {s : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t)
    (T : ∀ Z : Local.Diagram 2, Set (SSet.π₀ (mapSpace (Local.part s).toDiagram Z))) (j : ℕ)
    (Z : Local.Diagram (j + 2)) :
    Set (SSet.π₀ (mapSpace (Local.part (cubeWith j t s)).toDiagram Z)) :=
  SSet.mapπ₀ (mapSpace.precomp (cubeSide hst j) Z ≫ readPart j s Z) ⁻¹' T (lastTwo j ⋙ Z)

/-- The classes on the cube are natural. -/
theorem isNaturalClass_cubeClasses {s : LowerSet (Local.Face 1 Local.pairIndex)}
    (hst : s ≤ t)
    {T : ∀ Z : Local.Diagram 2, Set (SSet.π₀ (mapSpace (Local.part s).toDiagram Z))}
    (hT : IsNaturalClass T) (j : ℕ) : IsNaturalClass (cubeClasses hst T j) := by
  intro Z Z' φ hF hc hF' hc' c hmem
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  have h := hT (Functor.whiskerLeft (lastTwo j) φ) (isInjectivelyFibrant_lastTwo j hF)
    (isSymmetricMonoidalComplete_curry_lastTwo hc) (isInjectivelyFibrant_lastTwo j hF')
    (isSymmetricMonoidalComplete_curry_lastTwo hc') _ hmem
  simp only [cubeClasses, Set.mem_preimage, SSet.mapπ₀_mk] at h ⊢
  rw [← NatTrans.comp_app_apply, Category.assoc, ← cubeTwoMaps_postcomp] at h
  exact h

/-- The classes one direction up are those read on the edge times the cube. -/
theorem cubeClasses_succ {s : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t)
    (T : ∀ Z : Local.Diagram 2, Set (SSet.π₀ (mapSpace (Local.part s).toDiagram Z))) (j : ℕ)
    (Z : Local.Diagram (j + 3)) :
    cubeClasses hst T (j + 1) Z = edgeWithClasses j t s (cubeClasses hst T j) Z := by
  refine Set.ext fun c ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [cubeClasses, edgeWithClasses, extrudeClasses, Set.mem_preimage, SSet.mapπ₀_mk]
  rfl

/-- **An extension in two directions holds relative to the boundary of the cube.** -/
theorem extendsOver_cubeWith {s : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t)
    {T : ∀ Z : Local.Diagram 2, Set (SSet.π₀ (mapSpace (Local.part s).toDiagram Z))}
    (hT : IsNaturalClass T)
    (h : ∀ C, IsSymmetricMonoidalComplete C →
      Local.ExtendsOver C (T (Local.model C)) (Local.Sub.homOfLE (Local.part_mono hst))) :
    ∀ (j : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)},
      IsSymmetricMonoidalComplete C → Local.ExtendsOver C (cubeClasses hst T j (Local.model C))
        (Local.Sub.homOfLE (Local.part_mono (cubeWith_le j t s)))
  | 0, C, hC => by
    let p₀ : (Local.part s).toDiagram ⟶ (Local.part (cubeWith 0 t s)).toDiagram := cubeSide hst 0
    have : IsIso p₀ := ⟨Local.Sub.homOfLE (Local.part_mono fun _ hG ↦ hG.2.resolve_right id),
      rfl, rfl⟩
    let q₀ : (Local.part t).toDiagram ⟶ (Local.part (cubeFaces 0 t)).toDiagram := 𝟙 _
    have : IsIso q₀ := inferInstanceAs (IsIso (𝟙 (Local.part t).toDiagram))
    have : Mono (Local.Sub.homOfLE (Local.part_mono hst)) := inferInstance
    have : Mono (Local.Sub.homOfLE (Local.part_mono (cubeWith_le 0 t s))) := inferInstance
    exact Local.ExtendsOver.of_square (Local.isTarget_of_isSymmetricMonoidalComplete hC)
      (α := Local.Sub.homOfLE (Local.part_mono (cubeWith_le 0 t s)))
      (α' := Local.Sub.homOfLE (Local.part_mono hst)) (p := p₀) (q := q₀)
      rfl (Local.isLocal_of_isIso _) (Local.isLocal_of_isIso _) (h C hC)
  | j + 1, C, hC => by
    rw [cubeClasses_succ]
    exact extendsOver_cubeWith_succ j t s (isNaturalClass_cubeClasses hst hT j)
      (fun C hC ↦ extendsOver_cubeWith hst hT h j hC) hC

/-! ### Unique extension -/

/-- Maps out of the long box whose old data carry a unit. -/
def longUnitClasses (Z : Local.Diagram 2) :
    Set (SSet.π₀ (mapSpace (Local.part Local.pairLong).toDiagram Z)) :=
  {c | ∃ hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z),
    SSet.mapπ₀ (mapSpace.precomp
      (Local.Sub.homOfLE (Local.part_mono Local.pairOld_le_long)) Z) c ∈ unitConfigurations hZ}

/-- Maps of diagrams keep them. -/
theorem isNaturalClass_longUnitClasses : IsNaturalClass longUnitClasses := by
  intro Z Z' φ _ _ _ hc' c hmem
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨hZ, h⟩ := hmem
  rw [SSet.mapπ₀_mk] at h
  refine ⟨hc', ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact π₀_mk_postcomp_mem_unitConfigurations φ hc' h

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- The components of maps out of the old data with the boundary of the cube carrying a unit on
the cube times the old data. -/
def boundaryUnitClasses (hC : IsSymmetricMonoidalComplete C) :
    Set (SSet.π₀ (mapSpace (Local.part (cubeOld j)).toDiagram (Local.model C))) :=
  Local.classesOver (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j) (unitClasses hC)

/-- **Unique extension over a step relative to the boundary of the cube.** -/
theorem extendsOver_pair_boundary (hC : IsSymmetricMonoidalComplete C) :
    Local.ExtendsOver C
      (Local.classesOver (Local.Sub.homOfLE (Local.part_mono (cubeOld_le_long j)))
        (boundaryUnitClasses hC))
      (Local.Sub.homOfLE (Local.part_mono (cubeLong_le j))) := by
  refine (extendsOver_cubeWith Local.pairLong_le isNaturalClass_longUnitClasses (fun C hC ↦
    (Local.extendsOver_pairLong hC).mono fun c hc ↦ ?_) j hC).mono fun c hc ↦ ?_
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨_, h⟩ := hc
    rw [SSet.mapπ₀_mk] at h
    exact Local.mk_mem_classesOver.2 h
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    have h := (mk_mem_unitClasses_iff hC _).1
      (Local.mk_mem_classesOver.1 (Local.mk_mem_classesOver.1 hc))
    rw [cubeClasses, Set.mem_preimage, SSet.mapπ₀_mk]
    refine ⟨isSymmetricMonoidalComplete_lastTwo_model hC, ?_⟩
    rw [SSet.mapπ₀_mk]
    have e : mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
        (cubeWith_mono j (t := Local.pairRegion) Local.pairOld_le_long))) (Local.model C) ≫
          mapSpace.precomp (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j)
            (Local.model C) ≫ readPart j _ (Local.model C) =
        (mapSpace.precomp (cubeSide Local.pairLong_le j) (Local.model C) ≫
          readPart j _ (Local.model C)) ≫ mapSpace.precomp
            (Local.Sub.homOfLE (Local.part_mono Local.pairOld_le_long)) (lastTwo j ⋙ Local.model C)
        := by
      rw [← Category.assoc, ← Canon.mapSpace.precomp_comp,
        ← cubeSide_comp Local.pairOld_le_long Local.pairLong_le j, Canon.mapSpace.precomp_comp,
        Category.assoc, cubePartMap_readPart, ← Category.assoc]
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e _) y
    exact (congrArg (fun x ↦ SSet.π₀.mk x ∈ _) e').mp h

end CobordismGeneral.Values
