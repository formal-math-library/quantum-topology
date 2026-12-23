import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Reversal
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.Other.Proofs.HigherCategory.SegalSpace.ImageEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MorphismClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TriangleClass

/-!
# The two homotopy categories of a Segal space

The homotopy category of `HigherCat` of a 1-uple Segal space is equivalent to that of
`Canon.SimplicialSpace` of its simplicial space of levels: the objects agree, and the classes of
arrows agree by reversing their paths.

## Main definitions and results

* `HigherCat.Bridge.toSegalHomotopy`: the functor, an equivalence.
* `HigherCat.Bridge.toSegalHomotopy_map_homOfEdge`: the class of an edge goes to that of the edge.
* `HigherCat.Bridge.hoCat_map_comp_toSegalHomotopy`: naturality.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Canon Canon.PathGroupoid

namespace HigherCat.Bridge

/-- Every point of the space of composition witnesses is given by a triangle with a path from
each of its vertices. -/
theorem exists_eq_compPathPoint (Z : SimplicialObject SSet.{0}) {x y z : (Z _⦋0⦌) _⦋0⦌}
    (φ : Δ[0] ⟶ compSpace Z x y z) :
    ∃ (t : (Z _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ Z _⦋0⦌)
      (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex Z t 0))
      (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
      (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex Z t 1))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
      (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex Z t 2))
      (hr₁ : intervalVertex 1 ≫ r = SSet.const z),
      φ = compSpace.pathPoint Z t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ := by
  obtain ⟨ρ, hρ⟩ := pathSpace.exists_ofHom_eq (φ ≫ hoPullback.path _ _)
  have ha := eq_const_yonedaEquiv (φ ≫ hoPullback.fst _ _)
  have c₀ : (φ ≫ hoPullback.fst _ _) ≫ lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 0 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  have c₁ : (φ ≫ hoPullback.snd _ _) ≫
      (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) :
        Δ[0] ⟶ Z _⦋0⦌ ⊗ (Z _⦋0⦌ ⊗ Z _⦋0⦌)) =
      (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 1 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)
  rw [← hρ, pathSpace.ofHom_ev] at c₀ c₁
  rw [ha] at c₀
  have hb : φ ≫ hoPullback.snd _ _ = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hb, Category.id_comp] at c₁
  refine ⟨SSet.yonedaEquiv (φ ≫ hoPullback.fst _ _), ρ ≫ fst _ _, ρ ≫ snd _ _ ≫ fst _ _,
    ρ ≫ snd _ _ ≫ snd _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_fst, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_fst]
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_snd_assoc, lift_fst, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_snd_assoc, lift_fst]
  · rw [← Category.assoc, ← c₀, Category.assoc, lift_snd_assoc, lift_snd, SSet.const_comp]
  · rw [← Category.assoc, ← c₁, lift_snd_assoc, lift_snd]
  · refine (hoPullback.mk_eta φ).symm.trans (hoPullback.mk_congr _ _ ha hb ?_)
    refine hρ.symm.trans (congrArg pathSpace.ofHom ?_)
    ext : 1
    · rw [lift_fst]
    · rw [lift_snd]
      ext : 1
      · rw [lift_fst, Category.assoc]
      · rw [lift_snd, Category.assoc]

section Segal

variable {Z : SimplicialObject SSet.{0}} [∀ a, SSet.KanComplex (Z.obj a)]
  {x y : (Z _⦋0⦌) _⦋0⦌}

/-- The paths reversed from those of a simplex restrict to a reversal of the paths restricted. -/
theorem isReversal_reindex {b : SimplexCategory} {T : Fin (b.len + 1) → (Z _⦋0⦌) _⦋0⦌}
    (u : (SimplicialSpace.vertexFibre Z T) _⦋0⦌) (P : Fin (b.len + 1) → (Δ[1] ⟶ Z _⦋0⦌))
    (h₀ : ∀ k, intervalVertex 0 ≫ P k =
      SSet.const ((SimplicialSpace.vertexMap Z b k).app _ u.simplex))
    (h₁ : ∀ k, intervalVertex 1 ≫ P k = SSet.const (T k))
    (hu : ∀ k, cls (SimplicialSpace.VertexFibreSimplex.edge u k) ≫
      cls (pathToEdge (P k) (h₀ k) (h₁ k)) = 𝟙 _)
    (θ : ⦋1⦌ ⟶ b) (h : ∀ i, ![x, y] i = T (θ.toOrderHom i))
    {t : (mapSpace Z x y) _⦋0⦌}
    (ht : ∀ hp₀ hp₁ hq₀ hq₁, t = SSet.yonedaEquiv (mapSpace.pathPoint Z
      ((Z.map θ.op).app _ u.simplex) (P (θ.toOrderHom 0)) (P (θ.toOrderHom 1))
        hp₀ hp₁ hq₀ hq₁)) :
    IsReversal t ((SimplicialSpace.vertexFibre.reindex θ h).app _ u) := by
  refine ⟨fun i => P (θ.toOrderHom i), fun i => (h₀ _).trans (congrArg SSet.const
      (SimplicialSpace.vertexFibre.const_map_apply θ i _ _).symm),
    fun i => (h₁ _).trans (congrArg SSet.const (h i).symm), ht _ _ _ _, fun i => ?_⟩
  refine (triangle_congr (c' := SSet.Edge.id (![x, y] i))
    ((hu (θ.toOrderHom i)).trans (cls_id _).symm) ?_ rfl ?_).trans (cls_id _)
  · exact pathEdge_edge_congr rfl
  · exact congrArg (fun w => (SSet.Edge.id w).edge) (h i).symm

/-- An arrow with constant paths is matched with itself. -/
theorem reversalEquiv_mk_point (a : (Z _⦋1⦌) _⦋0⦌) (hs : edgeSource Z a = x)
    (ht : edgeTarget Z a = y)
    (h : ∀ i, ![x, y] i = (SimplicialSpace.vertexMap Z ⦋1⦌ i).app _ a) :
    reversalEquiv (SSet.π₀.mk (mapSpace.point Z a hs ht)) =
      SSet.π₀.mk (SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌) a h) := by
  refine reversalEquiv_mk ⟨![SSet.const x, SSet.const y], ?_, ?_,
    (mapSpace.yonedaEquiv_pathPoint_const Z a hs ht).symm, fun i => ?_⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact (SSet.comp_const _ _).trans (congrArg SSet.const (h 0))
    · exact (SSet.comp_const _ _).trans (congrArg SSet.const (h 1))
  · exact Fin.forall_fin_two.2 ⟨SSet.comp_const _ _, SSet.comp_const _ _⟩
  · refine (triangle_congr (a := SSet.Edge.id (![x, y] i)) (b := SSet.Edge.id (![x, y] i))
      (c := SSet.Edge.id (![x, y] i)) (by rw [cls_id, Category.comp_id]) ?_ ?_ rfl).trans
      (cls_id _)
    · exact (MultiSimplicialSpace.ofSimplex_edge a h i).symm
    · fin_cases i <;>
        exact (SimplicialSpace.yonedaEquiv_const_edge _).symm.trans (pathToEdge_edge _ _ _).symm

/-- A map of simplicial spaces carries reversals to reversals. -/
theorem IsReversal.map {Z' : SimplicialObject SSet.{0}} [∀ a, SSet.KanComplex (Z'.obj a)]
    (φ : Z ⟶ Z') {t : (mapSpace Z x y) _⦋0⦌}
    {s : (SimplicialSpace.vertexFibre Z (a := ⦋1⦌) ![x, y]) _⦋0⦌} (hts : IsReversal t s) :
    IsReversal ((mapSpace.map φ x y).app (op ⦋0⦌) t)
      ((SimplicialSpace.vertexFibre.map φ (y := ![(φ.app (op ⦋0⦌)).app _ x,
        (φ.app (op ⦋0⦌)).app _ y]) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).app _ s) := by
  obtain ⟨P, h₀, h₁, rfl, hs⟩ := hts
  have hv : ∀ i : Fin 2, (φ.app (op ⦋0⦌)).app _
      ((SimplicialSpace.vertexMap Z ⦋1⦌ i).app (op ⦋0⦌) s.simplex) =
      (SimplicialSpace.vertexMap Z' ⦋1⦌ i).app _ ((φ.app (op ⦋1⦌)).app _ s.simplex) := fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (op ⦋0⦌)) s.simplex
  have hw : ∀ i : Fin 2, ![(φ.app (op ⦋0⦌)).app _ x, (φ.app (op ⦋0⦌)).app _ y] i =
      (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (![x, y] i) := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  refine ⟨fun i => P i ≫ φ.app (op ⦋0⦌), fun i => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [← Category.assoc, h₀, SSet.const_comp]
    exact congrArg SSet.const (hv i)
  · rw [← Category.assoc, h₁, SSet.const_comp]
    exact congrArg SSet.const (hw i).symm
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
      (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
    rw [pathSpace.ofHom_map, lift_map]
  · refine (triangle_congr (c' := SSet.Edge.id _)
      (triangle_map (φ.app (op ⦋0⦌)) ((hs i).trans (cls_id _).symm)) ?_ ?_ ?_).trans (cls_id _)
    · exact rfl
    · exact (SSet.yonedaEquiv_comp _ _).symm
    · rw [SSet.Edge.map_id]
      exact congrArg (fun w => (SSet.Edge.id w).edge) (hw i).symm

/-- The classes of the images of a point of a space of arrows agree. -/
theorem heq_reversalEquiv_map {Z' : SimplicialObject SSet.{0}}
    [∀ a, SSet.KanComplex (Z'.obj a)] (φ : Z ⟶ Z') (t : (mapSpace Z x y) _⦋0⦌)
    {x' y' : (Z' _⦋0⦌) _⦋0⦌} (hx : (φ.app (op ⦋0⦌)).app _ x = x')
    (hy : (φ.app (op ⦋0⦌)).app _ y = y') (hf) (hg) :
    HEq (reversalEquiv (SSet.π₀.mk ((hoPullback.map (φ.app (op ⦋1⦌)) (𝟙 (Δ[0] : SSet.{0}))
        (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) hf hg :
          mapSpace Z x y ⟶ mapSpace Z' x' y').app (op ⦋0⦌) t)))
      (SimplicialSpace.HomotopyCategory.mapHom φ x y (reversalEquiv (SSet.π₀.mk t))) := by
  subst hx hy
  obtain ⟨s, hs⟩ := exists_isReversal t
  rw [reversalEquiv_mk hs, SimplicialSpace.HomotopyCategory.mapHom, SSet.mapπ₀_mk]
  exact heq_of_eq (reversalEquiv_mk (hs.map φ))

end Segal

section Functor

variable {X : NUpleSimplicialSpace.{0} 1}

/-- The map of the levels given by a map. -/
def zeroSliceMap {Y : NUpleSimplicialSpace.{0} 1} (f : X ⟶ Y) : X.zeroSlice ⟶ Y.zeroSlice :=
  Functor.whiskerRight (NUpleSimplicialSpace.curryMap f)
    ((evaluation _ _).obj (op (zeroIndex 0)))

variable (hX : IsSegalSpace X.zeroSlice)

/-- A class of arrows as a morphism of the homotopy category of the levels. -/
noncomputable def segalClass (x y : X.Obj)
    (q : Quot (IsEquivalentObj (X.homSpace x y))) :
    ({ pt := X.objZero x } : SimplicialSpace.HomotopyCategory X.zeroSlice
      (canon_isSegalSpace hX)) ⟶ { pt := X.objZero y } :=
  haveI : ∀ a, SSet.KanComplex (X.zeroSlice.obj a) := fun a => hX.1 a.unop.len
  Quot.lift
    (fun a => reversalEquiv
      (SSet.π₀.mk (a : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌)))
    (fun _ _ h => congrArg reversalEquiv h) q

/-- The classes of arrows are the morphisms of the homotopy category of the levels. -/
theorem segalClass_bijective (x y : X.Obj) : Function.Bijective (segalClass hX x y) := by
  have : ∀ a, SSet.KanComplex (X.zeroSlice.obj a) := fun a => hX.1 a.unop.len
  refine ⟨fun u v huv => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep u
    obtain ⟨b, rfl⟩ := Quot.exists_rep v
    exact Quot.sound ((reversalEquiv (Z := X.zeroSlice) (x := X.objZero x)
      (y := X.objZero y)).injective huv)
  · obtain ⟨u, hu⟩ := (reversalEquiv (Z := X.zeroSlice) (x := X.objZero x)
      (y := X.objZero y)).surjective c
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    exact ⟨Quot.mk _ a, hu⟩

/-- The class of an identity arrow is the identity. -/
theorem segalClass_idHom (x : X.Obj) : segalClass hX x x (Quot.mk _ (X.idHom x)) = 𝟙 _ := by
  have : ∀ a, SSet.KanComplex (X.zeroSlice.obj a) := fun a => hX.1 a.unop.len
  have hv : ∀ i, ![X.objZero x, X.objZero x] i =
      (SimplicialSpace.vertexMap X.zeroSlice ⦋1⦌ i).app _
        ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)) :=
    Fin.forall_fin_two.2 ⟨(mapSpace.edgeSource_σ X.zeroSlice _).symm,
      (mapSpace.edgeTarget_σ X.zeroSlice _).symm⟩
  refine (congrArg (fun w : (mapSpace X.zeroSlice (X.objZero x) (X.objZero x)) _⦋0⦌ =>
    reversalEquiv (SSet.π₀.mk w))
      ((X.idHom_eq_idPoint x).trans (mapSpace.idPoint_eq_point _ _))).trans ?_
  refine (reversalEquiv_mk_point _ _ _ hv).trans ?_
  exact (congrArg SSet.π₀.mk (SimplicialSpace.vertexFibre.reindex_ofSimplex
    (SimplexCategory.σ (0 : Fin 1)) _ _ _ hv)).symm

/-- The classes of the sides of a witness compose to that of its composite. -/
theorem segalClass_comp (x y z : X.Obj) (t : (X.compSpace x y z).Obj) :
    segalClass hX x y (Quot.mk _ (NUpleSimplicialSpace.objMap (X.compFirst x y z) t)) ≫
        segalClass hX y z (Quot.mk _ (NUpleSimplicialSpace.objMap (X.compSecond x y z) t)) =
      segalClass hX x z (Quot.mk _ (NUpleSimplicialSpace.objMap (X.compComposite x y z) t)) := by
  have : ∀ a, SSet.KanComplex (X.zeroSlice.obj a) := fun a => hX.1 a.unop.len
  let t' : (compSpace X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero z)) _⦋0⦌ := t
  obtain ⟨σ, p, q, r, hp₀, hp₁, hq₀, hq₁, hr₀, hr₁, hφ⟩ :=
    exists_eq_compPathPoint X.zeroSlice (SSet.yonedaEquiv.symm t')
  have ht : t' = SSet.yonedaEquiv
      (compSpace.pathPoint X.zeroSlice σ p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁) :=
    (SSet.yonedaEquiv.apply_symm_apply t').symm.trans (congrArg SSet.yonedaEquiv hφ)
  let T : Fin 3 → (X.zeroSlice _⦋0⦌) _⦋0⦌ := ![X.objZero x, X.objZero y, X.objZero z]
  let P : Fin 3 → (Δ[1] ⟶ X.zeroSlice _⦋0⦌) := ![p, q, r]
  have h₀ : ∀ k : Fin 3, intervalVertex 0 ≫ P k =
      SSet.const ((SimplicialSpace.vertexMap X.zeroSlice ⦋2⦌ k).app _ σ) := fun k => by
    fin_cases k
    exacts [hp₀, hq₀, hr₀]
  have h₁ : ∀ k : Fin 3, intervalVertex 1 ≫ P k = SSet.const (T k) := fun k => by
    fin_cases k
    exacts [hp₁, hq₁, hr₁]
  choose e _ he using fun k => exists_symm (pathToEdge (P k) (h₀ k) (h₁ k))
  let u : (SimplicialSpace.vertexFibre X.zeroSlice (a := ⦋2⦌) T) _⦋0⦌ :=
    { simplex := σ
      path := fun k => edgePath (e k)
      path_zero := fun k => edgePath_zero (e k)
      path_one := fun k => edgePath_one (e k) }
  have hu : ∀ k, cls (SimplicialSpace.VertexFibreSimplex.edge u k) ≫
      cls (pathToEdge (P k) (h₀ k) (h₁ k)) = 𝟙 _ := fun k => by
    refine Eq.trans ?_ (he k)
    exact congrArg (fun r => cls r ≫ _) (SSet.Edge.ext (pathEdge_edgePath (e k) _ _))
  have side : ∀ (j : Fin 3) (a c : X.Obj) (w : (X.homSpace a c).Obj)
      (k : ∀ i, ![X.objZero a, X.objZero c] i =
        T ((SimplexCategory.δ j).toOrderHom i)),
      (∀ h₀ h₁ h₂ h₃, (w : (mapSpace X.zeroSlice (X.objZero a) (X.objZero c)) _⦋0⦌) =
        SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice
          ((X.zeroSlice.map (SimplexCategory.δ j).op).app _ σ)
          (P ((SimplexCategory.δ j).toOrderHom 0)) (P ((SimplexCategory.δ j).toOrderHom 1))
          h₀ h₁ h₂ h₃)) →
      segalClass hX a c (Quot.mk _ w) =
        SSet.mapπ₀ (SimplicialSpace.vertexFibre.reindex (SimplexCategory.δ j) k)
          (SSet.π₀.mk u) := fun j a c w k hw =>
    (reversalEquiv_mk (isReversal_reindex u P h₀ h₁ hu _ k hw)).trans (SSet.mapπ₀_mk _ _).symm
  rw [side 2 x y _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) ?_,
    side 0 y z _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) ?_,
    side 1 x z _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) ?_]
  · exact SimplicialSpace.HomClass.comp_triangle (canon_isSegalSpace hX) _ (𝟙 ⦋2⦌)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) _ _ _
  · intro _ _ _ _
    exact (congrArg ((compSpace.composite X.zeroSlice _ _ _).app (op ⦋0⦌)) ht).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (compSpace.pathPoint_composite _ _ _ _ _ _ _ _ _ _ _)))
  · intro _ _ _ _
    exact (congrArg ((compSpace.second X.zeroSlice _ _ _).app (op ⦋0⦌)) ht).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (compSpace.pathPoint_second _ _ _ _ _ _ _ _ _ _ _)))
  · intro _ _ _ _
    exact (congrArg ((compSpace.first X.zeroSlice _ _ _).app (op ⦋0⦌)) ht).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (compSpace.pathPoint_first _ _ _ _ _ _ _ _ _ _ _)))

/-- The functor from the homotopy category of a Segal space of `HigherCat` to that of
`Canon.SimplicialSpace`. -/
noncomputable def toSegalHomotopy :
    hoCat X ⥤ SimplicialSpace.HomotopyCategory X.zeroSlice (canon_isSegalSpace hX) :=
  hoCat.lift (fun x => { pt := X.objZero x }) (segalClass hX) (segalClass_idHom hX)
    (segalClass_comp hX)

/-- The functor between the two homotopy categories is an equivalence. -/
instance toSegalHomotopy_isEquivalence : (toSegalHomotopy hX).IsEquivalence :=
  have h := hoCat.lift_full_and_faithful (HoCatSanity.hasComposites_of_isSegalSpace X hX)
    (fun x : X.Obj => ({ pt := X.objZero x } :
      SimplicialSpace.HomotopyCategory X.zeroSlice (canon_isSegalSpace hX)))
    (segalClass hX) (segalClass_idHom hX) (segalClass_comp hX) (segalClass_bijective hX)
  { faithful := h.2
    full := h.1
    essSurj := ⟨fun c => by
      obtain ⟨x, hx⟩ := objZero_surjective X c.pt
      exact ⟨hoCat.mk x, ⟨eqToIso (congrArg SimplicialSpace.HomotopyCategory.mk hx)⟩⟩⟩ }

/-- The functor sends the class of an edge to the class of that edge. -/
theorem toSegalHomotopy_map_homOfEdge {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    (toSegalHomotopy hX).map (hoCat.homOfEdge e hs ht) =
      eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk hs.symm) ≫
        SimplicialSpace.HomotopyCategory.imageEdge (canon_isSegalSpace hX) (𝟙 X.zeroSlice) e ≫
          eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk ht) := by
  have : ∀ a, SSet.KanComplex (X.zeroSlice.obj a) := fun a => hX.1 a.unop.len
  have key : ∀ (a b : (X.zeroSlice _⦋0⦌) _⦋0⦌) (ha : edgeSource X.zeroSlice e = a)
      (hb : edgeTarget X.zeroSlice e = b)
      (k : ∀ i, ![a, b] i = (SimplicialSpace.vertexMap X.zeroSlice ⦋1⦌ i).app _ e),
      (SSet.π₀.mk (SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌) e k) :
          ({ pt := a } : SimplicialSpace.HomotopyCategory X.zeroSlice (canon_isSegalSpace hX)) ⟶
            { pt := b }) =
        eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk ha.symm) ≫
          SimplicialSpace.HomotopyCategory.imageEdge (canon_isSegalSpace hX) (𝟙 X.zeroSlice) e ≫
            eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk hb) := by
    rintro a b rfl rfl k
    exact ((Category.id_comp (SimplicialSpace.HomotopyCategory.imageEdge (canon_isSegalSpace hX)
      (𝟙 X.zeroSlice) e ≫ 𝟙 _)).trans (Category.comp_id _)).symm
  exact (hoCat.lift_map_homMk _ _ _ _ _).trans
    ((reversalEquiv_mk_point e hs ht (Fin.forall_fin_two.2 ⟨hs.symm, ht.symm⟩)).trans
      (key _ _ hs ht _))

/-- The functor commutes with the functors induced by maps. -/
theorem hoCat_map_comp_toSegalHomotopy {Y : NUpleSimplicialSpace.{0} 1}
    (hY : IsSegalSpace Y.zeroSlice) (f : X ⟶ Y) :
    hoCat.map f ⋙ toSegalHomotopy hY =
      toSegalHomotopy hX ⋙ SimplicialSpace.HomotopyCategory.map (zeroSliceMap f) := by
  have : ∀ a, SSet.KanComplex (X.zeroSlice.obj a) := fun a => hX.1 a.unop.len
  have : ∀ a, SSet.KanComplex (Y.zeroSlice.obj a) := fun a => hY.1 a.unop.len
  have hz : ∀ x : X.Obj, ((zeroSliceMap f).app (op ⦋0⦌)).app _ (X.objZero x) =
      Y.objZero (NUpleSimplicialSpace.objMap f x) := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) x
  refine hoCat.functor_ext (fun x => congrArg SimplicialSpace.HomotopyCategory.mk (hz x).symm)
    fun x y a => ?_
  rw [Functor.comp_map, Functor.comp_map, hoCat.map_map_homMk]
  have e : (toSegalHomotopy hX).map (hoCat.homMk a) = segalClass hX x y (Quot.mk _ a) :=
    hoCat.lift_map_homMk _ _ _ _ _
  rw [e]
  refine (heq_of_eq (hoCat.lift_map_homMk _ _ _ _ _)).trans ?_
  refine heq_reversalEquiv_map (zeroSliceMap f) a (hz x) (hz y) ?_ ?_
  · rw [lift_map, comp_lift, ← (zeroSliceMap f).naturality, ← (zeroSliceMap f).naturality]
  · refine (lift_map _ _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg₂ lift ((SSet.const_comp _ _).trans (congrArg SSet.const (hz x)))
      ((SSet.const_comp _ _).trans (congrArg SSet.const (hz y)))

end Functor

end HigherCat.Bridge
