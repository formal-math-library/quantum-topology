import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Cells

/-!
# Chains of surfaces along a map of branes

The map of chains given by a map of branes commutes with the boundary, composition and disjoint
union, and sends strips and thin annuli to strips and thin annuli.

## Main definitions

* `ChainFactorization.mapChains`: the map of chains.
* `ChainFactorization.BoundaryIso.unionMapBranes`: relabelling the branes of a union.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory
open CellList (boundaryChain glueChain)

variable {L L' : Type u} (f : L → L') {α α' β β' γ : OpenClosedBoundary L}

namespace BoundaryIso

/-- An identification with `f` applied to the branes on both sides. -/
def mapBranes (e : BoundaryIso α β) : BoundaryIso (mapBoundary f α) (mapBoundary f β) :=
  ⟨e.closed, e.intervals, fun o => congrArg f (e.src_eq o), fun o => congrArg f (e.tgt_eq o)⟩

/-- Applying `f` to the branes of a union is the union of doing so to its parts. -/
def unionMapBranes (α β : OpenClosedBoundary L) :
    BoundaryIso ((mapBoundary f α).union (mapBoundary f β)) (mapBoundary f (α.union β)) where
  closed := Equiv.refl _
  intervals := Equiv.refl _
  src_eq o := by
    induction o using Fin.addCases with
    | left i =>
      exact (congrArg f (Fin.append_left α.src β.src i)).trans
        (Fin.append_left (f ∘ α.src) (f ∘ β.src) i).symm
    | right i =>
      exact (congrArg f (Fin.append_right α.src β.src i)).trans
        (Fin.append_right (f ∘ α.src) (f ∘ β.src) i).symm
  tgt_eq o := by
    induction o using Fin.addCases with
    | left i =>
      exact (congrArg f (Fin.append_left α.tgt β.tgt i)).trans
        (Fin.append_left (f ∘ α.tgt) (f ∘ β.tgt) i).symm
    | right i =>
      exact (congrArg f (Fin.append_right α.tgt β.tgt i)).trans
        (Fin.append_right (f ∘ α.tgt) (f ∘ β.tgt) i).symm

/-- A union of two identifications that keep every position keeps every position. -/
theorem union_val_of_val (e : BoundaryIso α α') (e' : BoundaryIso β β')
    (hc : α.numClosed = α'.numClosed) (ho : α.numOpen = α'.numOpen)
    (he : ∀ c, (e.closed c).val = c.val) (he' : ∀ c, (e'.closed c).val = c.val)
    (hi : ∀ o, (e.intervals o).val = o.val) (hi' : ∀ o, (e'.intervals o).val = o.val) :
    (∀ c, ((e.union e').closed c).val = c.val) ∧ ∀ o, ((e.union e').intervals o).val = o.val := by
  refine ⟨fun c => ?_, fun o => ?_⟩
  · rw [union_closed_val]
    split
    · exact he _
    · rw [he']
      simp only
      omega
  · rw [union_intervals_val]
    split
    · exact hi _
    · rw [hi']
      simp only
      omega

end BoundaryIso

variable (K : Type w) [Field K] [CharZero K] (d : ℤ)

/-- The map of chains that applies `f` to the branes of every surface. -/
def mapChains : SurfaceChains K d α β →ₗ[K] SurfaceChains K d (mapBoundary f α) (mapBoundary f β) :=
  liftChains (fun l => chainClass K d (l.mapBranes f)) (respectsRelations_mapBranes f)

variable {K d}

/-- The map of chains at the chain of a surface. -/
theorem mapChains_chainClass {l : CellList α β} (hl : l.IsNodal) :
    mapChains f K d (chainClass K d l) = chainClass K d (l.mapBranes f) :=
  liftChains_chainClass _ hl

theorem mapChains_mem {n : ℤ} {x : SurfaceChains K d α β} (hx : x ∈ chainsOfDegree K d α β n) :
    mapChains f K d x ∈ chainsOfDegree K d _ _ n :=
  mem_of_mem_chainsOfDegree _ _ (fun l hl e => by
    rw [mapChains_chainClass f hl, ← e, ← CellList.degree_mapBranes f l]
    exact chainClass_mem _) hx

theorem mapChains_boundaryChain (x : SurfaceChains K d α β) :
    mapChains f K d (boundaryChain K d α β x) =
      boundaryChain K d _ _ (mapChains f K d x) := by
  refine DFunLike.congr_fun (f := mapChains f K d ∘ₗ boundaryChain K d α β)
    (g := boundaryChain K d _ _ ∘ₗ mapChains f K d) (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, boundaryChain_chainClass hl,
    mapChains_chainClass f hl, boundaryChain_chainClass (hl.mapBranes f), CellList.boundarySum,
    map_signedSum_chainClass _ (g := fun t => chainClass K d (t.mapBranes f))
      (fun t ht => mapChains_chainClass f (CellList.isNodal_boundaryTerms d hl ht).1),
    CellList.boundarySum, CellList.boundaryTerms_mapBranes]
  simp only [signedSum, List.map_map]
  rfl

theorem mapChains_glueChain (x : SurfaceChains K d α β) (y : SurfaceChains K d β γ) :
    mapChains f K d (glueChain K d α β γ x y) =
      glueChain K d _ _ _ (mapChains f K d x) (mapChains f K d y) := by
  refine DFunLike.congr_fun (f := mapChains f K d ∘ₗ glueChain K d α β γ x)
    (g := glueChain K d _ _ _ (mapChains f K d x) ∘ₗ mapChains f K d)
    (surfaceChains_ext fun r hr => ?_) y
  refine DFunLike.congr_fun
    (f := mapChains f K d ∘ₗ (glueChain K d α β γ).flip (chainClass K d r))
    (g := (glueChain K d _ _ _).flip (mapChains f K d (chainClass K d r)) ∘ₗ mapChains f K d)
    (surfaceChains_ext fun l hl => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [glueChain_chainClass hl hr, mapChains_chainClass f hl, mapChains_chainClass f hr,
    glueChain_chainClass (hl.mapBranes f) (hr.mapBranes f), CellList.glueSum,
    map_signedSum_chainClass _ (g := fun t => chainClass K d (t.mapBranes f))
      (fun t ht => mapChains_chainClass f (CellList.isNodal_glueTerms hl hr d ht)),
    CellList.glueSum, CellList.glueTerms_mapBranes]
  simp only [signedSum, List.map_map]
  rfl

theorem mapChains_surfaceRelabel (e : BoundaryIso α β) :
    mapChains f K d (surfaceRelabel K d e) = surfaceRelabel K d (e.mapBranes f) := by
  rw [surfaceRelabel, mapChains_chainClass f (isNodal_relabelling_iso e),
    CellList.mapBranes_relabelling]
  rfl

/-- The map of chains commutes with disjoint union, up to relabelling the branes of a union. -/
theorem mapChains_unionChains (x : SurfaceChains K d α α') (y : SurfaceChains K d β β') :
    glueChain K d _ _ _
        (CellList.unionChains K d _ _ _ _ (mapChains f K d x) (mapChains f K d y))
        (surfaceRelabel K d (BoundaryIso.unionMapBranes f α' β')) =
      glueChain K d _ _ _ (surfaceRelabel K d (BoundaryIso.unionMapBranes f α β))
        (mapChains f K d (CellList.unionChains K d α α' β β' x y)) := by
  let C := (glueChain K d ((mapBoundary f α).union (mapBoundary f β)) _ _).flip
    (surfaceRelabel K d (BoundaryIso.unionMapBranes f α' β'))
  let C' := glueChain K d _ _ (mapBoundary f (α'.union β'))
    (surfaceRelabel K d (BoundaryIso.unionMapBranes f α β))
  let U := CellList.unionChains K d (mapBoundary f α) (mapBoundary f α') (mapBoundary f β)
    (mapBoundary f β')
  let V := CellList.unionChains K d α α' β β'
  show C (U (mapChains f K d x) (mapChains f K d y)) = C' (mapChains f K d (V x y))
  refine DFunLike.congr_fun (f := C ∘ₗ U (mapChains f K d x) ∘ₗ mapChains f K d)
    (g := C' ∘ₗ mapChains f K d ∘ₗ V x) (surfaceChains_ext fun r hr => ?_) y
  refine DFunLike.congr_fun
    (f := C ∘ₗ U.flip (mapChains f K d (chainClass K d r)) ∘ₗ mapChains f K d)
    (g := C' ∘ₗ mapChains f K d ∘ₗ V.flip (chainClass K d r))
    (surfaceChains_ext fun l hl => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, C, C', U, V, surfaceRelabel]
  rw [mapChains_chainClass f hl, mapChains_chainClass f hr, CellList.unionChains_chainClass,
    CellList.unionChains_chainClass, mapChains_chainClass f (hl.disjointUnion hr),
    glueChain_chainClass ((hl.mapBranes f).disjointUnion (hr.mapBranes f))
      (isNodal_relabelling_iso _),
    glueChain_chainClass (isNodal_relabelling_iso _) ((hl.disjointUnion hr).mapBranes f),
    CellList.glueSum_relabelling_iso_right _
      ((hl.mapBranes f).disjointUnion (hr.mapBranes f)),
    CellList.glueSum_relabelling_iso_left _ ((hl.disjointUnion hr).mapBranes f)]
  refine congrArg _ ?_
  simp only [CellList.disjointUnion_eq, CellList.reindex, CellList.mapBranes, List.map_append,
    List.map_map]
  refine congrArg₂ (· ++ ·) ?_ ?_ <;> refine List.map_congr_left fun z _ => ?_ <;>
    cases z <;>
    simp [CellList.leftItem, CellList.rightItem, CellItem.transport, CellItem.mapBranes,
      BoundaryIso.refl, BoundaryIso.symm, BoundaryIso.unionMapBranes, mapWord, List.map_map,
      Function.comp_def] <;> rfl

/-- The comparisons of unions are compatible with rebracketing. -/
theorem surfaceRelabel_unionMapBranes_assoc (α β γ : OpenClosedBoundary L) :
    glueChain K d _ _ _
        (CellList.unionChains K d _ _ _ _ (surfaceRelabel K d (BoundaryIso.unionMapBranes f α β))
          (surfaceId K d (mapBoundary f γ)))
        (glueChain K d _ _ _ (surfaceRelabel K d (BoundaryIso.unionMapBranes f (α.union β) γ))
          (mapChains f K d (surfaceRelabel K d (BoundaryIso.assoc α β γ)))) =
      glueChain K d _ _ _
        (surfaceRelabel K d
          (BoundaryIso.assoc (mapBoundary f α) (mapBoundary f β) (mapBoundary f γ)))
        (glueChain K d _ _ _
          (CellList.unionChains K d _ _ _ _ (surfaceId K d (mapBoundary f α))
            (surfaceRelabel K d (BoundaryIso.unionMapBranes f β γ)))
          (surfaceRelabel K d (BoundaryIso.unionMapBranes f α (β.union γ)))) := by
  simp only [← surfaceRelabel_refl]
  rw [mapChains_surfaceRelabel, unionChains_surfaceRelabel, unionChains_surfaceRelabel,
    glueChain_surfaceRelabel, glueChain_surfaceRelabel, glueChain_surfaceRelabel,
    glueChain_surfaceRelabel]
  have h₁ := BoundaryIso.union_val_of_val (BoundaryIso.unionMapBranes f α β)
    (BoundaryIso.refl (mapBoundary f γ)) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  have h₂ := BoundaryIso.union_val_of_val (BoundaryIso.refl (mapBoundary f α))
    (BoundaryIso.unionMapBranes f β γ) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl
  let a := BoundaryIso.assoc (mapBoundary f α) (mapBoundary f β) (mapBoundary f γ)
  exact congrArg _ (BoundaryIso.ext_apply (fun c => (h₁.1 c).trans (h₂.1 (a.closed c)).symm)
    fun o => (h₁.2 o).trans (h₂.2 (a.intervals o)).symm)

/-- The comparisons of unions are compatible with the exchange. -/
theorem surfaceRelabel_unionMapBranes_swap (α β : OpenClosedBoundary L) :
    glueChain K d _ _ _
        (surfaceRelabel K d (BoundaryIso.swap (mapBoundary f α) (mapBoundary f β)))
        (surfaceRelabel K d (BoundaryIso.unionMapBranes f β α)) =
      glueChain K d _ _ _ (surfaceRelabel K d (BoundaryIso.unionMapBranes f α β))
        (mapChains f K d (surfaceRelabel K d (BoundaryIso.swap α β))) := by
  rw [mapChains_surfaceRelabel, glueChain_surfaceRelabel, glueChain_surfaceRelabel]
  exact congrArg _ (BoundaryIso.ext_apply (fun _ => rfl) fun _ => rfl)

/-- The comparisons of unions of two maps of branes compose to that of their composite. -/
theorem surfaceRelabel_unionMapBranes_comp {L'' : Type u} (g : L' → L'')
    (α β : OpenClosedBoundary L) :
    glueChain K d _ _ _
        (surfaceRelabel K d (BoundaryIso.unionMapBranes g (mapBoundary f α) (mapBoundary f β)))
        (mapChains g K d (surfaceRelabel K d (BoundaryIso.unionMapBranes f α β))) =
      surfaceRelabel K d (BoundaryIso.unionMapBranes (g ∘ f) α β) := by
  rw [mapChains_surfaceRelabel, glueChain_surfaceRelabel]
  exact congrArg _ (BoundaryIso.ext_apply (fun _ => rfl) fun _ => rfl)

/-- The identity of branes changes no chain. -/
theorem mapChains_id (x : SurfaceChains K d α β) : mapChains id K d x = x := by
  refine DFunLike.congr_fun (g := LinearMap.id) (surfaceChains_ext fun l hl => ?_) x
  rw [mapChains_chainClass id hl, LinearMap.id_apply, CellList.mapBranes]
  exact congrArg _ ((List.map_congr_left fun y _ => CellItem.mapBranes_id y).trans (List.map_id l))

/-- Two maps of branes in succession are their composite. -/
theorem mapChains_mapChains {L'' : Type u} (g : L' → L'') (x : SurfaceChains K d α β) :
    mapChains g K d (mapChains f K d x) = mapChains (g ∘ f) K d x := by
  refine DFunLike.congr_fun (f := mapChains g K d ∘ₗ mapChains f K d)
    (g := (mapChains (g ∘ f) K d : SurfaceChains K d α β →ₗ[K] _))
    (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply, mapChains_chainClass f hl, mapChains_chainClass g (hl.mapBranes f),
    mapChains_chainClass (g ∘ f) hl]
  refine congrArg _ (List.map_map.trans (List.map_congr_left fun y _ => ?_))
  exact CellItem.mapBranes_mapBranes f y g

end ChainFactorization
