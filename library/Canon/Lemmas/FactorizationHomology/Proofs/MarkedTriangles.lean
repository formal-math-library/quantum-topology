/-
The triangles of families of planes that lift to planes with the first one marked.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLifts
import Canon.Lemmas.FactorizationHomology.IsotopySimplices
import Canon.Lemmas.FactorizationHomology.MarkedCharts

/-!
# Triangles that lift to marked planes

A 2-simplex of the ∞-category of surfaces consists of two maps of families, a third one and a path
from it to their composite.

## Main results

* `FactorizationHomology.Mkd2Op.exists_isFirstMarkedLift_planes_iff`: over non-empty families of
  planes it lifts to planes of which the first one is marked exactly when both maps, and every map
  of the path, send the origin of the first plane to the origin of the first plane.
* `FactorizationHomology.Mkd2Op.exists_isFirstMarkedLiftUpTo_one_iff`,
  `FactorizationHomology.Mkd2Op.exists_isFirstMarkedLiftUpTo_two_iff`: it lifts to planes of which
  the first one is marked until the second or third vertex exactly when the map to this vertex
  forgets the first plane and the map before it keeps its origin.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A triangle determines its two morphisms and its path. -/
theorem eq_of_triangle_eq {X Y Z : Fam U hC} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z}
    {γ : Path h (f ≫ g)} {γ' : Path h' (f' ≫ g')} (e : triangle f g γ = triangle f' g' γ') :
    f = f' ∧ g = g' ∧ ∀ t, γ t = γ' t := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · exact eq_of_heq ((heq_of_eq (CoherentNerve.edge₀₁_triangle f g _ _).symm).trans
      ((congr_arg_heq CoherentNerve.edge₀₁ e).trans
        (heq_of_eq (CoherentNerve.edge₀₁_triangle f' g' _ _))))
  · exact eq_of_heq ((heq_of_eq (CoherentNerve.edge₁₂_triangle f g _ _).symm).trans
      ((congr_arg_heq CoherentNerve.edge₁₂ e).trans
        (heq_of_eq (CoherentNerve.edge₁₂_triangle f' g' _ _))))
  · have h : Fam.pathEdge γ = Fam.pathEdge γ' := eq_of_heq
      ((heq_of_eq (CoherentNerve.twoCell_triangle f g _ _).symm).trans
        ((congr_arg_heq CoherentNerve.twoCell e).trans
          (heq_of_eq (CoherentNerve.twoCell_triangle f' g' _ _))))
    have k := congrArg (fun z => Fam.simplexMap z (stdSimplexHomeomorphUnitInterval.symm t)) h
    exact (congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)).symm.trans
      (k.trans (congrArg γ' (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)))

/-- A 2-simplex with vertices `X`, `Y` and `Z` is the triangle of two morphisms and a path to
their composite. -/
private theorem exists_eq_triangle (σ : (OperadicNerve U hC) _⦋2⦌) {X Y Z : Fam U hC}
    (hX : (σ.obj ⟨⟨0⟩⟩ : Fam U hC) = X) (hY : (σ.obj ⟨⟨1⟩⟩ : Fam U hC) = Y)
    (hZ : (σ.obj ⟨⟨2⟩⟩ : Fam U hC) = Z) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (γ : Path h (f ≫ g)), σ = triangle f g γ := by
  subst hX hY hZ
  obtain ⟨h, γ, e⟩ := exists_triangle_eq (CoherentNerve.edge₀₁ σ) (CoherentNerve.edge₁₂ σ) σ
    ((congrArg ((OperadicNerve U hC).δ 2) (CoherentNerve.eq_triangle σ)).trans
      (CoherentNerve.δ_two_triangle _ _ _ _))
    ((congrArg ((OperadicNerve U hC).δ 0) (CoherentNerve.eq_triangle σ)).trans
      (CoherentNerve.δ_zero_triangle _ _ _ _))
  exact ⟨_, _, h, γ, e.symm⟩

end InfinityCat.OperadicNerve

namespace FactorizationHomology.Mkd2Op

open MarkedPointSurface Bridge

/-- The map of families of planes sends the first plane into the first plane and the origin to the
origin. -/
def FixesFirstOrigin {m n : ℕ} (F : Disk2Op.planes.{u} (m + 1) ⟶ Disk2Op.planes.{u} (n + 1)) :
    Prop :=
  ∃ e : Surface.plane.{u} false ⟶ Surface.plane.{u} false, F.1 (0 : Fin (m + 1)) =
    Sum.inr ⟨(0 : Fin (n + 1)), e⟩ ∧
      Surface.Hom.toContinuousMap e (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0

section Lifts

variable {A B C : Families.{u}}

/-- The map of families of surfaces keeps the marked points and covers them. -/
private def RespectsMarks (A B : Families.{u}) (F : forgetFam.obj A ⟶ forgetFam.obj B) : Prop :=
  (∀ (i : Fin A.1) (j : Fin B.1) (f : (A.2 i).surface ⟶ (B.2 j).surface),
    F.1 i = Sum.inr ⟨j, f⟩ →
      ∀ x, (Surface.forget false).map f x ∈ (B.2 j).marks ↔ x ∈ (A.2 i).marks) ∧
  ∀ (j : Fin B.1), ∀ y ∈ (B.2 j).marks, ∃ (i : Fin A.1) (f : (A.2 i).surface ⟶ (B.2 j).surface),
    F.1 i = Sum.inr ⟨j, f⟩ ∧ y ∈ Set.range ((Surface.forget false).map f)

/-- The component of families of surfaces under one of marked families. -/
private abbrev forgetComponent {i : Fin A.1} (c : Fam.Component A B i) :
    Fam.Component (forgetFam.obj A) (forgetFam.obj B) i :=
  mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
    (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false) forgetMarksFunctor c

/-- The component of a map of marked surfaces over a component. -/
private theorem eq_inr_of_map {F : A ⟶ B} {i : Fin A.1} {j : Fin B.1}
    {f : (A.2 i).surface ⟶ (B.2 j).surface} (h : (forgetFam.map F).1 i = Sum.inr ⟨j, f⟩) :
    ∃ g : A.2 i ⟶ B.2 j, F.1 i = Sum.inr ⟨j, g⟩ ∧ g.1 = f := by
  change forgetComponent (F.1 i) = _ at h
  rcases hF : F.1 i with c | ⟨j', g⟩
  · rw [hF] at h
    exact absurd h (by simp [forgetComponent, mapComponent])
  · rw [hF] at h
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨g, rfl, eq_of_heq hg⟩

/-- The maps of families of surfaces that come from maps of marked surfaces. -/
private theorem respectsMarks_iff {F : forgetFam.obj A ⟶ forgetFam.obj B} :
    RespectsMarks A B F ↔ ∃ F' : A ⟶ B, CoversMarks F' ∧ forgetFam.map F' = F := by
  refine ⟨fun ⟨h, hc⟩ => ?_, ?_⟩
  · have key : ∀ i, ∃ c : Fam.Component A B i, forgetComponent c = F.1 i := fun i => by
      rcases hF : F.1 i with c | ⟨j, f⟩
      · exact ⟨Sum.inl c, rfl⟩
      · exact ⟨Sum.inr ⟨j, f, h i j f hF⟩, rfl⟩
    choose c hc' using key
    have hi {i j} {g : A.2 i ⟶ B.2 j} (hg : c i = Sum.inr ⟨j, g⟩) : F.1 i = Sum.inr ⟨j, g.1⟩ :=
      (hc' i).symm.trans (congrArg forgetComponent hg)
    let F' : A ⟶ B := ⟨c, fun i j g hg => F.2.1 i j g.1 (hi hg),
      fun i i' j g g' hii' hg hg' => F.2.2 i i' j g.1 g'.1 hii' (hi hg) (hi hg')⟩
    have hF' : forgetFam.map F' = F := Subtype.ext (funext hc')
    refine ⟨F', fun j y hy => ?_, hF'⟩
    obtain ⟨i, f, hf, hy⟩ := hc j y hy
    obtain ⟨g, hg, rfl⟩ := eq_inr_of_map ((congrFun (congrArg Subtype.val hF') i).trans hf)
    exact ⟨i, g, hg, hy⟩
  · rintro ⟨F, hF, rfl⟩
    refine ⟨fun i j f hf => ?_, fun j y hy => ?_⟩
    · obtain ⟨g, -, rfl⟩ := eq_inr_of_map hf
      exact g.2
    · obtain ⟨i, g, hg, hy⟩ := hF j y hy
      exact ⟨i, g.1, congrArg forgetComponent hg, hy⟩

/-- The triangle under a triangle of marked surfaces. -/
private theorem forgetMarks_of_eq_triangle {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    {γ : Path h (f ≫ g)} {x : (Mkd2Op.{u}).1 _⦋2⦌} (e : x.1 = OperadicNerve.triangle f g γ) :
    ∃ γ' : Path (forgetFam.map h) (forgetFam.map f ≫ forgetFam.map g),
      (∀ t, γ' t = forgetFam.map (γ t)) ∧
        forgetMarks.app _ x = OperadicNerve.triangle _ _ γ' := by
  obtain ⟨x, hm⟩ := x
  obtain rfl : x = _ := e
  exact ⟨_, fun _ => rfl, nerveMap_triangle continuous_val _ _ _⟩

/-- **The triangles under triangles of marked surfaces** with given vertices. -/
private theorem exists_obj_eq_iff {f : forgetFam.obj A ⟶ forgetFam.obj B}
    {g : forgetFam.obj B ⟶ forgetFam.obj C} {h : forgetFam.obj A ⟶ forgetFam.obj C}
    (γ : Path h (f ≫ g)) :
    (∃ x : (Mkd2Op.{u}).1 _⦋2⦌, forgetMarks.app _ x = OperadicNerve.triangle f g γ ∧
      x.1.obj ⟨⟨0⟩⟩ = A ∧ x.1.obj ⟨⟨1⟩⟩ = B ∧ x.1.obj ⟨⟨2⟩⟩ = C) ↔
        RespectsMarks A B f ∧ RespectsMarks B C g ∧ ∀ t, RespectsMarks A C (γ t) := by
  simp only [respectsMarks_iff]
  constructor
  · rintro ⟨x, hx, hA, hB, hC⟩
    obtain ⟨f', g', h', γ', e⟩ := OperadicNerve.exists_eq_triangle x.1 hA hB hC
    obtain ⟨γ₀, hγ₀, hy⟩ := forgetMarks_of_eq_triangle e
    obtain ⟨ef, eg, eγ⟩ := eq_of_triangle_eq (hy.symm.trans hx)
    have cf : CoversMarks f' := (edgeCovers_edge_iff f').1
      (((congrArg ((OperadicNerve _ _).δ 2) e).trans (δ_two_triangle f' g' γ')) ▸
        x.2 (SimplexCategory.δ (n := 1) 2))
    have cg : CoversMarks g' := (edgeCovers_edge_iff g').1
      (((congrArg ((OperadicNerve _ _).δ 0) e).trans (δ_zero_triangle f' g' γ')) ▸
        x.2 (SimplexCategory.δ (n := 1) 0))
    exact ⟨⟨f', cf, ef⟩, ⟨g', cg, eg⟩, fun t => ⟨γ' t,
      coversMarks_of_path γ' (coversMarks_comp_of cf cg) t, (hγ₀ t).symm.trans (eγ t)⟩⟩
  · rintro ⟨⟨f, cf, rfl⟩, ⟨g, cg, rfl⟩, hγ⟩
    choose γ' cγ hγ using hγ
    let δ : Path (γ' 0) (f ≫ g) :=
      { toFun := γ'
        continuous_toFun := (isInducing_famFunctor_map _ _).continuous_iff.2
          (γ.continuous.congr fun t => (hγ t).symm)
        source' := rfl
        target' := injective_famFunctor_map _ _
          ((hγ 1).trans (γ.target.trans (forgetFam.map_comp f g).symm)) }
    refine ⟨⟨OperadicNerve.triangle f g δ, triangle_mem δ cf cg (cγ 0)⟩, ?_, rfl, rfl, rfl⟩
    exact (nerveMap_triangle continuous_val _ _ _).trans (triangle_congr rfl rfl hγ)

end Lifts

section Planes

variable {l m n : ℕ}

/-- The origins of a family of planes. -/
private def origins (n : ℕ) : Points (Disk2Op.planes.{u} n) :=
  ⟨fun _ => ModelDisk.ofPlane 0, fun _ => ModelDisk.not_isBoundaryPoint_orthant_empty _⟩

/-- Planes without marked point. -/
private def unmarkedPlanes (n : ℕ) : Families.{u} :=
  ⟨n, fun _ => plane⟩

/-- Planes, the first one marked at its origin, or none. -/
private def planesAt (s : Prop) [Decidable s] (n : ℕ) : Families.{u} :=
  if s then markFam (origins n) else unmarkedPlanes n

private theorem respectsMarks_origins_iff
    {F : Disk2Op.planes.{u} (m + 1) ⟶ Disk2Op.planes.{u} (n + 1)} :
    RespectsMarks (markFam (origins (m + 1))) (markFam (origins (n + 1))) F ↔
      FixesFirstOrigin F := by
  refine ⟨fun ⟨h, hc⟩ => ?_, fun ⟨e, he, h0⟩ => ?_⟩
  · obtain ⟨i, f, hf, x, hx⟩ := hc (0 : Fin (n + 1)) (ModelDisk.ofPlane 0)
      (Finset.mem_singleton_self _)
    have hm := (h i _ f hf x).1 (hx ▸ Finset.mem_singleton_self _)
    change x ∈ (if i.val = 0 then ({ModelDisk.ofPlane 0} : Finset _) else ∅) at hm
    split_ifs at hm with hi
    · obtain rfl := Finset.mem_singleton.1 hm
      obtain rfl : i = (0 : Fin (m + 1)) := Fin.ext hi
      exact ⟨f, hf, hx⟩
    · exact absurd hm (Finset.notMem_empty _)
  · have h : FixesFirst (origins (m + 1)) (origins (n + 1)) F := fun i hi => by
      obtain rfl : i = (0 : Fin (m + 1)) := Fin.ext hi
      exact ⟨(0 : Fin (n + 1)), e, he, rfl, h0⟩
    exact respectsMarks_iff.2 ⟨markHom h m.succ_pos, coversMarks_markHom h m.succ_pos,
      famFunctor_map_markHom h m.succ_pos⟩

private theorem respectsMarks_plane_iff {A : Families.{u}}
    {F : forgetFam.obj A ⟶ Disk2Op.planes.{u} n} :
    RespectsMarks A (unmarkedPlanes n) F ↔
      ∀ i, (A.2 i).marks.Nonempty → Fam.Hom.index F i = none := by
  refine ⟨fun h i ⟨x, hx⟩ => ?_, fun h => ⟨fun i j f hF x => ?_, fun _ y hy =>
    absurd hy (Finset.notMem_empty y)⟩⟩
  · by_contra hi
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨f, hf⟩ := Fam.Hom.exists_of_index_eq_some F hj
    exact absurd ((h.1 i j f hf x).2 hx) (Finset.notMem_empty _)
  · refine iff_of_false (Finset.notMem_empty _) fun hx => ?_
    exact absurd ((Fam.Hom.index_of_eq_inr F hF).symm.trans (h i ⟨x, hx⟩)) (Option.some_ne_none _)

private theorem planesAt_fst (s : Prop) [Decidable s] (n : ℕ) : (planesAt.{u} s n).1 = n := by
  unfold planesAt
  split_ifs <;> rfl

private theorem planesAt_snd (s : Prop) [Decidable s] (n : ℕ) :
    ∀ i : Fin (planesAt.{u} s n).1,
      (planesAt.{u} s n).2 i = if i.val = 0 ∧ s then markedPlane else plane := by
  by_cases hs : s
  · rw [planesAt, if_pos hs]
    intro i
    by_cases h : i.val = 0
    · simp only [markFam, origins, if_pos h, if_pos (And.intro h hs)]
      rfl
    · simp only [markFam, if_neg h, if_neg (fun k : i.val = 0 ∧ s => h k.1)]
      rfl
  · rw [planesAt, if_neg hs]
    exact fun i => (if_neg fun k => hs k.2).symm

/-- The vertices of a lift with the first plane marked until a vertex. -/
private theorem isFirstMarkedLiftUpTo_iff_obj {r : ℕ} {f : Disk2Op.planes.{u} l ⟶ Disk2Op.planes m}
    {g : Disk2Op.planes.{u} m ⟶ Disk2Op.planes n} {h : Disk2Op.planes.{u} l ⟶ Disk2Op.planes n}
    (γ : Path h (f ≫ g)) (hl : 0 < r → 0 < l) (hm : 1 < r → 0 < m) (hn : 2 < r → 0 < n)
    (x : (Mkd2Op.{u}).1 _⦋2⦌) :
    IsFirstMarkedLiftUpTo r x (OperadicNerve.triangle f g γ) ↔
      forgetMarks.app _ x = OperadicNerve.triangle f g γ ∧ x.1.obj ⟨⟨0⟩⟩ = planesAt (0 < r) l ∧
        x.1.obj ⟨⟨1⟩⟩ = planesAt (1 < r) m ∧ x.1.obj ⟨⟨2⟩⟩ = planesAt (2 < r) n := by
  refine and_congr_right fun hx => ⟨fun h => ?_, fun ⟨h0, h1, h2⟩ => ?_⟩
  · have key (i : Fin 3) (k : ℕ)
        (hk : ((forgetMarks.app _ x).obj ⟨⟨i⟩⟩ : SurfaceFamilies.{u}).1 = k) :
        (x.1.obj ⟨⟨i⟩⟩ : Families.{u}) = planesAt (i.val < r) k :=
      eq_of_marked_rule (c := fun v => v = 0 ∧ i.val < r) (h.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i))
        (planesAt_snd _ _) (hk.trans (planesAt_fst _ _).symm)
    exact ⟨key 0 l (by rw [hx]; rfl), key 1 m (by rw [hx]; rfl), key 2 n (by rw [hx]; rfl)⟩
  · have key (i : Fin 3) : ∃ k, (x.1.obj ⟨⟨i⟩⟩ : Families.{u}) = planesAt (i.val < r) k ∧
        (i.val < r → 0 < k) := by
      fin_cases i
      exacts [⟨l, h0, hl⟩, ⟨m, h1, hm⟩, ⟨n, h2, hn⟩]
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      obtain ⟨k, hk, -⟩ := key i
      change ∀ a : Fin (x.1.obj ⟨⟨i⟩⟩).1, (x.1.obj ⟨⟨i⟩⟩).2 a =
        if a.val = 0 ∧ i.val < r then markedPlane else plane
      rw [hk]
      exact planesAt_snd _ _
    · obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      obtain ⟨k, hk, h⟩ := key i
      change 0 < (x.1.obj ⟨⟨i⟩⟩).1
      rw [hk, planesAt_fst]
      exact h hv

private theorem respectsMarks_unmarkedPlanes_iff
    {F : Disk2Op.planes.{u} (m + 1) ⟶ Disk2Op.planes.{u} n} :
    RespectsMarks (markFam (origins (m + 1))) (unmarkedPlanes n) F ↔
      Fam.Hom.index F (0 : Fin (m + 1)) = none := by
  refine respectsMarks_plane_iff.trans
    ⟨fun h => h (0 : Fin (m + 1)) ⟨_, Finset.mem_singleton_self _⟩, fun h i ⟨x, hx⟩ => ?_⟩
  change x ∈ (if i.val = 0 then ({ModelDisk.ofPlane 0} : Finset _) else ∅) at hx
  split_ifs at hx with hi
  · obtain rfl : i = (0 : Fin (m + 1)) := Fin.ext hi
    exact h
  · exact absurd hx (Finset.notMem_empty _)

/-- The index map is the same along a path. -/
private theorem index_path {X Y : SurfaceFamilies.{u}} {F G : X ⟶ Y} (γ : Path F G)
    (t : unitInterval) : Fam.Hom.index (γ t) = Fam.Hom.index G :=
  (((Fam.isLocallyConstant_hom_index X Y).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace t 1).trans (congrArg Fam.Hom.index γ.target)

/-- **The triangles with a first-marked lift.** A 2-simplex of surfaces between non-empty families
of planes, with maps `f` and `g` and the path `γ` to their composite, lifts to planes with the
origin of the first one marked exactly when `f`, `g` and all maps of the path `γ` send the origin of
the first plane to the origin of the first plane. -/
theorem exists_isFirstMarkedLift_planes_iff
    {f : Disk2Op.planes.{u} (l + 1) ⟶ Disk2Op.planes.{u} (m + 1)}
    {g : Disk2Op.planes.{u} (m + 1) ⟶ Disk2Op.planes.{u} (n + 1)}
    {h : Disk2Op.planes.{u} (l + 1) ⟶ Disk2Op.planes.{u} (n + 1)} (γ : Path h (f ≫ g)) :
    (∃ x, IsFirstMarkedLift x (OperadicNerve.triangle f g γ)) ↔
      FixesFirstOrigin f ∧ FixesFirstOrigin g ∧ ∀ t, FixesFirstOrigin (γ t) := by
  simp only [← respectsMarks_origins_iff]
  exact Iff.trans (exists_congr fun x => (isFirstMarkedLiftUpTo_three_iff x _).symm.trans
    (isFirstMarkedLiftUpTo_iff_obj γ (fun _ => l.succ_pos) (fun _ => m.succ_pos)
      (fun _ => n.succ_pos) x)) (exists_obj_eq_iff (A := markFam (origins (l + 1)))
        (B := markFam (origins (m + 1))) (C := markFam (origins (n + 1))) γ)

/-- **The triangles that forget a marked plane at once.** A 2-simplex of surfaces between families
of planes lifts to planes of which only the first one of the first family is marked, at its origin,
exactly when its first map `f` forgets this plane. -/
theorem exists_isFirstMarkedLiftUpTo_one_iff
    {f : Disk2Op.planes.{u} (l + 1) ⟶ Disk2Op.planes.{u} m}
    {g : Disk2Op.planes.{u} m ⟶ Disk2Op.planes.{u} n}
    {h : Disk2Op.planes.{u} (l + 1) ⟶ Disk2Op.planes.{u} n} (γ : Path h (f ≫ g)) :
    (∃ x, IsFirstMarkedLiftUpTo 1 x (OperadicNerve.triangle f g γ)) ↔
      Fam.Hom.index f (0 : Fin (l + 1)) = none := by
  refine Iff.trans (exists_congr fun x => isFirstMarkedLiftUpTo_iff_obj γ (fun _ => l.succ_pos)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) x)
    ((exists_obj_eq_iff (A := markFam (origins (l + 1))) (B := unmarkedPlanes m)
      (C := unmarkedPlanes n) γ).trans ?_)
  refine ⟨fun h => respectsMarks_unmarkedPlanes_iff.1 h.1, fun h =>
    ⟨respectsMarks_unmarkedPlanes_iff.2 h, respectsMarks_plane_iff.2 fun i ⟨x, hx⟩ =>
      absurd hx (Finset.notMem_empty _), fun t => respectsMarks_unmarkedPlanes_iff.2 ?_⟩⟩
  exact (congrFun (index_path γ t) _).trans ((Fam.Hom.index_comp f g _).trans
    (congrArg (Option.bind · (Fam.Hom.index g)) h))

/-- **The triangles that forget a marked plane in the second step.** A 2-simplex of surfaces between
families of planes lifts to planes of which the first ones of the first two families are marked, at
their origins, exactly when its first map `f` sends the origin of the first plane to the origin of
the first plane and its second map `g` forgets this plane. -/
theorem exists_isFirstMarkedLiftUpTo_two_iff
    {f : Disk2Op.planes.{u} (l + 1) ⟶ Disk2Op.planes.{u} (m + 1)}
    {g : Disk2Op.planes.{u} (m + 1) ⟶ Disk2Op.planes.{u} n}
    {h : Disk2Op.planes.{u} (l + 1) ⟶ Disk2Op.planes.{u} n} (γ : Path h (f ≫ g)) :
    (∃ x, IsFirstMarkedLiftUpTo 2 x (OperadicNerve.triangle f g γ)) ↔
      FixesFirstOrigin f ∧ Fam.Hom.index g (0 : Fin (m + 1)) = none := by
  refine Iff.trans (exists_congr fun x => isFirstMarkedLiftUpTo_iff_obj γ (fun _ => l.succ_pos)
    (fun _ => m.succ_pos) (fun h => absurd h (by decide)) x)
    ((exists_obj_eq_iff (A := markFam (origins (l + 1))) (B := markFam (origins (m + 1)))
      (C := unmarkedPlanes n) γ).trans ?_)
  refine ⟨fun h => ⟨respectsMarks_origins_iff.1 h.1, respectsMarks_unmarkedPlanes_iff.1 h.2.1⟩,
    fun ⟨hf, hg⟩ => ⟨respectsMarks_origins_iff.2 hf, respectsMarks_unmarkedPlanes_iff.2 hg,
      fun t => respectsMarks_unmarkedPlanes_iff.2 ?_⟩⟩
  obtain ⟨e, he, -⟩ := hf
  exact (congrFun (index_path γ t) _).trans ((Fam.Hom.index_comp f g _).trans
    ((congrArg (Option.bind · (Fam.Hom.index g)) (Fam.Hom.index_of_eq_inr f he)).trans hg))

end Planes

end FactorizationHomology.Mkd2Op

end
