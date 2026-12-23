import Canon.InfinityCat.LittleCubesOperad

/-!
# The stabilisation maps of the little cubes

The product of a rectilinear embedding of the open cube `(-1, 1)^k` with the identity of the
interval `(-1, 1)` is a rectilinear embedding of the cube `(-1, 1)^(k+1)`.  This gives a functor
from the category of operators of the little `k`-cubes to that of the little `(k+1)`-cubes, which
is the identity on objects, and a map of ∞-operads `E_k ⟶ E_{k+1}`.

## Main definitions

* `ComplementaryLemmas.LittleCubes.stabilize`: the product of a rectilinear embedding with the interval.
* `ComplementaryLemmas.LittleCubes.stabilizeHom`: the same for the morphisms of families of cubes.
* `ComplementaryLemmas.LittleCubes.stabilization`: the map of ∞-operads `E_k ⟶ E_{k+1}`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory InfinityCat

noncomputable section

namespace ComplementaryLemmas.LittleCubes

variable {k : ℕ}

/-- The product `c × id` of a rectilinear embedding `c` of the open cube `(-1, 1)^k` with the
identity of the interval `(-1, 1)`: the rectilinear embedding of the cube `(-1, 1)^(k+1)` that
applies `c` to the first `k` coordinates and does not move the last one. -/
def stabilize (c : RectEmb k) : RectEmb (k + 1) :=
  ⟨(Fin.snoc c.scale 1, Fin.snoc c.shift 0), fun i => by
      cases i using Fin.lastCases with
      | last => simp
      | cast i => simpa using c.scale_pos i, fun x hx i _ => by
      cases i using Fin.lastCases with
      | last => simpa using hx (Fin.last k) trivial
      | cast i =>
        simpa [RectEmb.toFun, Fin.init] using
          c.toFun_mem (x := Fin.init x) (fun j _ => hx j.castSucc trivial) i trivial⟩

private theorem init_toFun_stabilize (c : RectEmb k) (x : Fin (k + 1) → ℝ) :
    Fin.init ((stabilize c).toFun x) = c.toFun (Fin.init x) :=
  funext fun i => by
    simp only [Fin.init, RectEmb.toFun, RectEmb.scale, RectEmb.shift, stabilize, Fin.snoc_castSucc]

private theorem stabilize_id : stabilize (RectEmb.id k) = RectEmb.id (k + 1) :=
  RectEmb.ext (funext fun i => by cases i using Fin.lastCases <;> simp [stabilize, RectEmb.id,
    RectEmb.scale]) (funext fun i => by cases i using Fin.lastCases <;> simp [stabilize,
      RectEmb.id, RectEmb.shift])

private theorem stabilize_comp (c' c : RectEmb k) :
    stabilize (c'.comp c) = (stabilize c').comp (stabilize c) :=
  RectEmb.ext (funext fun i => by cases i using Fin.lastCases <;> simp [stabilize, RectEmb.comp,
    RectEmb.scale]) (funext fun i => by cases i using Fin.lastCases <;> simp [stabilize,
      RectEmb.comp, RectEmb.scale, RectEmb.shift])

private theorem continuous_stabilize : Continuous (stabilize : RectEmb k → RectEmb (k + 1)) := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => ?_)) _ <;> cases i using Fin.lastCases with
  | last => simpa using continuous_const
  | cast i =>
    simp only [Fin.snoc_castSucc]
    first
    | exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    | exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

private theorem disjoint_stabilize {c c' : RectEmb k} (h : Disjoint c.image c'.image) :
    Disjoint (stabilize c).image (stabilize c').image := by
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  refine h ⟨Fin.init x, fun j _ => hx j.castSucc trivial, rfl⟩
    ⟨Fin.init y, fun j _ => hy j.castSucc trivial, ?_⟩
  rw [← init_toFun_stabilize, ← init_toFun_stabilize, hxy]

/-- The product with the interval of what a morphism does to one cube. -/
private def stabilizeSlot {n : ℕ} (s : CubeFam.Slot k n) : CubeFam.Slot (k + 1) n :=
  s.map id fun s => ⟨s.1, stabilize s.2⟩

private theorem stabilizeSlot_eq_inr {n : ℕ} {s : CubeFam.Slot k n} {j : Fin n}
    {c : RectEmb (k + 1)} (h : stabilizeSlot s = Sum.inr ⟨j, c⟩) :
    ∃ b, s = Sum.inr ⟨j, b⟩ ∧ stabilize b = c := by
  obtain _ | ⟨j', b⟩ := s
  · exact (Sum.inl_ne_inr h).elim
  · cases Sum.inr.inj h
    exact ⟨b, rfl, rfl⟩

private theorem continuous_stabilizeSlot (n : ℕ) :
    Continuous (stabilizeSlot : CubeFam.Slot k n → CubeFam.Slot (k + 1) n) :=
  continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk.comp continuous_stabilize)

private theorem stabilizeSlot_comp {m n : ℕ} (g : Fin m → CubeFam.Slot k n)
    (s : CubeFam.Slot k m) :
    stabilizeSlot (CubeFam.Slot.comp g s) =
      CubeFam.Slot.comp (fun i => stabilizeSlot (g i)) (stabilizeSlot s) := by
  obtain _ | ⟨j, b⟩ := s
  · rfl
  · change stabilizeSlot (Sum.map _ _ (g j)) = Sum.map _ _ (stabilizeSlot (g j))
    obtain _ | ⟨j', b'⟩ := g j
    · rfl
    · exact congrArg (fun c => (Sum.inr ⟨j', c⟩ : CubeFam.Slot (k + 1) n)) (stabilize_comp b' b)

/-- The product of a morphism of families of `k`-cubes with the interval: it has the same map of
pointed sets, and embeds each cube by the product of its rectilinear embedding with the identity
of the interval. -/
def stabilizeHom {m n : ℕ} (f : CubeFam.Hom k m n) : CubeFam.Hom (k + 1) m n :=
  ⟨fun i => stabilizeSlot (f.1 i), fun i i' j c c' hii' h h' => by
    obtain ⟨b, hb, rfl⟩ := stabilizeSlot_eq_inr h
    obtain ⟨b', hb', rfl⟩ := stabilizeSlot_eq_inr h'
    exact disjoint_stabilize (f.2 i i' j b b' hii' hb hb')⟩

private theorem stabilizeHom_id (n : ℕ) :
    stabilizeHom (CubeFam.Hom.id k n) = CubeFam.Hom.id (k + 1) n :=
  Subtype.ext (funext fun i =>
    congrArg (fun c => (Sum.inr ⟨i, c⟩ : CubeFam.Slot (k + 1) n)) stabilize_id)

private theorem stabilizeHom_comp {l m n : ℕ} (f : CubeFam.Hom k l m) (g : CubeFam.Hom k m n) :
    stabilizeHom (f.comp g) = (stabilizeHom f).comp (stabilizeHom g) :=
  Subtype.ext (funext fun i => stabilizeSlot_comp g.1 (f.1 i))

private def stabilizeMap (m n : ℕ) :
    TopCat.of (CubeFam.Hom k m n) ⟶ TopCat.of (CubeFam.Hom (k + 1) m n) :=
  TopCat.ofHom ⟨stabilizeHom, Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_stabilizeSlot n).comp ((continuous_apply i).comp continuous_subtype_val)) _⟩

/-- The stabilisation functor from the simplicial category of operators of the little `k`-cubes to
that of the little `(k+1)`-cubes: the identity on objects, and on morphisms the product with the
interval `(-1, 1)`. -/
def stabilizationFunctor (k : ℕ) : EnrichedFunctor SSet.{0} (CubeFam k) (CubeFam (k + 1)) where
  obj n := (n : ℕ)
  map m n := TopCat.toSSet.map (stabilizeMap m n)
  map_id n := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext
    exact stabilizeHom_id n
  map_comp l m n := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext q
    exact stabilizeHom_comp q.1 q.2

/-- The *stabilisation map* `E_k ⟶ E_{k+1}` of the ∞-operads of little cubes, in any universe: the
map of homotopy coherent nerves of the functor that is the identity on the objects `⟨n⟩` and takes
the product of the rectilinear embeddings with the interval `(-1, 1)`. -/
def stabilization (k : ℕ) : SSet.uliftFunctor.{u, 0}.obj (LittleCubesOperad k) ⟶
    SSet.uliftFunctor.{u, 0}.obj (LittleCubesOperad (k + 1)) :=
  SSet.uliftFunctor.{u, 0}.map
    { app := fun _ => ↾fun s => s.comp SSet (stabilizationFunctor k)
      naturality := fun _ _ _ => rfl }

end ComplementaryLemmas.LittleCubes
