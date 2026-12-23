import Canon.InfinityCat.LittleCubesOperad
import Canon.Lemmas.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Canon.Lemmas.FactorizationHomology.MfldOperad

/-!
# Rectilinear embeddings of cubes in the operadic nerve of framed manifolds

## Main definitions and results

* `FactorizationHomology.FrOp.ofNerve_app_mem_rectilinearPart_iff`: the simplex of a chain of
  morphisms is rectilinear exactly when all composites along the chain are.
* `FactorizationHomology.EmbClass.nerveMap_app_edge`, `EmbClass.exists_two_simplex_of_joined`:
  edges and homotopies of the category of a class of embeddings, seen in `FrOp n`.
* `FactorizationHomology.RectMap.lerp`: convex combinations of rectilinear maps.
* `FactorizationHomology.Emb1.ofRectFamily`: the embedding of cubes in one cube given by
  rectilinear maps with disjoint images.
* `FactorizationHomology.rectHomeomorphCubeFam`: rectilinear embeddings of `k` cubes in one
  cube are the active morphisms `⟨k⟩ → ⟨1⟩` of the little cubes operad, as spaces.
-/

universe w

open CategoryTheory Simplicial Opposite Topology InfinityCat
open scoped unitInterval MonoidalCategory

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

theorem FrFam.simplexMap_constSimplex {X Y : FrFam.{w} n} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    FrFam.simplexMap (CoherentNerve.constSimplex f d) t = f := by
  rw [CoherentNerve.constSimplex, FrFam.simplexMap_naturality, FrFam.simplexMap_homEquiv']

/-- The simplex of a chain of morphisms of families is rectilinear exactly when all the
composites along the chain are. -/
theorem FrOp.ofNerve_app_mem_rectilinearPart_iff {d : SimplexCategoryᵒᵖ}
    (x : ComposableArrows (FrFam.{w} n) d.unop.len) :
    (FrOp.ofNerve n).app d x ∈ (FrOp.rectilinearPart n).obj d ↔
      ∀ (a b : Fin (d.unop.len + 1)) (h : a ≤ b), (x.map (homOfLE h)).IsRectilinear := by
  constructor
  · intro hx a b h
    obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
      ⟨stdSimplex.vertex 0⟩
    have h1 := hx ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ _
      (SimplicialCategory.homEquiv' (C := SimplicialThickening (ULift (Fin (d.unop.len + 1)))) _ _
        (CoherentNerve.edgePath (⟨a⟩ : ULift (Fin (d.unop.len + 1))) ⟨b⟩ h)) t
    have h2 := FrFam.simplexMap_constSimplex (x.map (homOfLE h)) (op ⦋0⦌) t
    exact h2 ▸ h1
  · intro hx i j d' e t
    have hij' : i.as ≤ j.as := SimplicialThickening.Path.le
      ((e : ComposableArrows (i ⟶ j) d'.unop.len).obj 0)
    have hij : i.as.down ≤ j.as.down := hij'
    have h2 := FrFam.simplexMap_constSimplex (x.map (homOfLE hij)) d' t
    exact h2.symm ▸ hx i.as.down j.as.down hij

namespace EmbClass

variable (A : EmbClass n)

theorem homEquiv'_eq {a b : Obj.{w} A} (f : a ⟶ b) :
    SimplicialCategory.homEquiv' a b f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

/-- The map from the nerve of the category of a class of embeddings sends the edge of an
embedding to the edge of the morphism of one-member families. -/
theorem nerveMap_app_edge {a b : Obj.{w} A} (e : a ⟶ b) :
    (nerveMap.{w} A).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (Obj.{w} A)).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom e.1)) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun h => CoherentNerve.ofOrderFunctor (C := FrFam.{w} n)
    (CoherentNerve.down.{0} 1 ⋙ ComposableArrows.mk₁ h)) ?_
  refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
  refine (congrArg (CoherentNerve.underlying A.functor).map
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans ?_
  refine (CoherentNerve.underlying_map _ _).trans ?_
  refine (FrFam.homEquiv'_symm_eq _).trans ?_
  have key : SimplicialCategory.homEquiv' a b e = TopCat.toSSetObj₀Equiv.symm e := homEquiv'_eq A e
  exact (congrArg (fun s => TopCat.toSSetObj₀Equiv ((A.functor.map a b).app _ s)) key).trans rfl

/-- Two embeddings of a class that are joined by a path in the class have homotopic edges in
the image of the nerve of the category of the class. -/
theorem exists_two_simplex_of_joined {a b : Obj.{w} A} {f g : a ⟶ b} (h : Joined f g) :
    ∃ S ∈ Set.range ((nerveMap.{w} A).app (op ⦋2⦌)),
      (FrOp.{w} n).δ 0 S = (FrOp.ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (FrFam.single.{w} b.down.1))) ∧
      (FrOp.{w} n).δ 1 S = (FrOp.ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (FrFam.singleHom f.1)) ∧
      (FrOp.{w} n).δ 2 S = (FrOp.ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (FrFam.singleHom g.1)) := by
  have he : ∃ e : (SimplicialCategory.sHom a b) _⦋1⦌,
      (SimplicialCategory.sHom a b).δ 1 e = SimplicialCategory.homEquiv' a b f ∧
        (SimplicialCategory.sHom a b).δ 0 e = SimplicialCategory.homEquiv' a b g := by
    rw [homEquiv'_eq, homEquiv'_eq]
    exact (exists_edge_toSSet_iff_joined (TopCat.of (a ⟶ b)) f g).2 h
  obtain ⟨S, h0, h1, h2⟩ := (CoherentNerve.exists_two_simplex_iff f g).2 he
  refine ⟨(nerveMap A).app _ S, ⟨S, rfl⟩, ?_, ?_, ?_⟩
  · refine (SSet.δ_naturality_apply (nerveMap A) 0 S).symm.trans ?_
    rw [h0, nerveMap_app_edge]
    exact congrArg _ (congrArg _ (FrFam.singleHom_id _))
  · refine (SSet.δ_naturality_apply (nerveMap A) 1 S).symm.trans ?_
    rw [h1, nerveMap_app_edge]
  · refine (SSet.δ_naturality_apply (nerveMap A) 2 S).symm.trans ?_
    rw [h2, nerveMap_app_edge]

end EmbClass

namespace RectMap

/-- The rectilinear embedding whose coefficients are the convex combination of those of two
rectilinear embeddings. -/
def lerp (ρ ρ' : RectMap n) (t : I) : RectMap n :=
  ⟨(fun i => (1 - (t : ℝ)) * ρ.scale i + t * ρ'.scale i,
    fun i => (1 - (t : ℝ)) * ρ.shift i + t * ρ'.shift i), fun i => by
    have h0 := t.2.1
    have h1 := t.2.2
    have ha := ρ.scale_pos i
    have ha' := ρ'.scale_pos i
    have hb : abs (ρ.shift i) + ρ.scale i ≤ 1 := (ρ.2 i).2
    have hb' : abs (ρ'.shift i) + ρ'.scale i ≤ 1 := (ρ'.2 i).2
    constructor
    · change 0 < (1 - (t : ℝ)) * ρ.scale i + t * ρ'.scale i
      rcases le_or_gt (t : ℝ) (1 / 2) with h | h
      · nlinarith [mul_nonneg h0 ha'.le]
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) ha.le]
    · change abs ((1 - (t : ℝ)) * ρ.shift i + t * ρ'.shift i) +
        ((1 - (t : ℝ)) * ρ.scale i + t * ρ'.scale i) ≤ 1
      have h2 : abs ((1 - (t : ℝ)) * ρ.shift i + t * ρ'.shift i) ≤
          (1 - (t : ℝ)) * abs (ρ.shift i) + t * abs (ρ'.shift i) := by
        calc abs ((1 - (t : ℝ)) * ρ.shift i + t * ρ'.shift i)
            ≤ abs ((1 - (t : ℝ)) * ρ.shift i) + abs ((t : ℝ) * ρ'.shift i) := abs_add_le _ _
          _ = (1 - (t : ℝ)) * abs (ρ.shift i) + t * abs (ρ'.shift i) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg h0]
      nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.2 h1),
        mul_le_mul_of_nonneg_left hb' h0]⟩

theorem continuous_lerp (ρ ρ' : RectMap n) : Continuous (lerp ρ ρ') := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_pi fun i =>
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
  · exact continuous_pi fun i =>
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)

theorem lerp_zero (ρ ρ' : RectMap n) : lerp ρ ρ' 0 = ρ :=
  RectMap.ext (funext fun i => by simp [lerp, RectMap.scale])
    (funext fun i => by simp [lerp, RectMap.shift])

theorem lerp_one (ρ ρ' : RectMap n) : lerp ρ ρ' 1 = ρ' :=
  RectMap.ext (funext fun i => by simp [lerp, RectMap.scale])
    (funext fun i => by simp [lerp, RectMap.shift])

end RectMap

namespace Emb1

/-- The embedding of the union of `k` cubes in the cube that is the rectilinear map `ρ c` on
the cube `c`, with its path of diagonal matrices, when the images are disjoint. -/
def ofRectFamily {k : ℕ} (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ)) :
    Emb1 (Sum.inl k : Piece n) (Sum.inl 1) :=
  ⟨(rectMap _ ρ, rectPath ρ),
    (isRectPair_iff.2 ⟨h, fun c => ⟨0, ρ c, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩ :
      IsRectPair _ _).isEmb1⟩

theorem isRect_ofRectFamily {k : ℕ} (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ)) :
    (ofRectFamily ρ h).IsRect :=
  isRectPair_iff.2 ⟨h, fun c => ⟨0, ρ c, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩

theorem ofRectFamily_congr {k : ℕ} {ρ ρ' : Fin k → RectMap n}
    (h : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ))
    (h' : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ')) (e : ρ = ρ') :
    ofRectFamily ρ h = ofRectFamily ρ' h' := by
  subst e
  rfl

/-- Every rectilinear embedding of cubes in the cube is given by rectilinear maps of the cube
with disjoint images. -/
theorem exists_eq_ofRectFamily {k : ℕ} (ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1))
    (hr : ε.IsRect) :
    ∃ (ρ : Fin k → RectMap n)
      (h : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ)),
      ε = ofRectFamily ρ h := by
  choose c' ρ hρ using hr.1.exists_rectMap
  have hm : ε.map = rectMap (fun _ : Fin k => (0 : Fin 1)) ρ :=
    ContinuousMap.ext fun p => (hρ p.1 p.2).trans (Prod.ext (Subsingleton.elim _ _) rfl)
  have hi : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ) :=
    hm ▸ hr.1.1.injective
  exact ⟨ρ, hi, eq_of_isRect_of_map_eq hr (isRect_ofRectFamily ρ hi) hm⟩

/-- The embedding given by rectilinear maps of the cube depends continuously on them. -/
theorem continuous_ofRectFamily {T : Type*} [TopologicalSpace T] {k : ℕ}
    (ρ : T → Fin k → RectMap n) (hρ : ∀ c, Continuous fun t => ρ t c)
    (h : ∀ t, Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) (ρ t))) :
    Continuous fun t => ofRectFamily (ρ t) (h t) := by
  have h1 : Continuous fun q : T × Fin k => ρ q.1 q.2 :=
    continuous_prod_of_discrete_right.2 hρ
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_const.prodMk (RectMap.continuous_apply_uncurry.comp
      ((h1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact RectMap.continuous_twist.comp
      ((h1.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- The embedding of a rectilinear embedding depends continuously on its coefficients. -/
theorem continuous_ofRect :
    Continuous (ofRect : RectMap n → Emb1 (Sum.inl 1 : Piece n) (Sum.inl 1)) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_fst.comp continuous_snd).prodMk
      (RectMap.continuous_apply_uncurry.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact RectMap.continuous_twist.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

end Emb1

/-! ### Comparison with the little cubes operad -/

theorem mem_cube_iff_mem_openCube (x : Fin n → ℝ) : x ∈ Cube n ↔ x ∈ openCube n := by
  simp [Cube, openCube, abs_lt]

/-- The rectilinear maps of the cube and the rectilinear embeddings of the little cubes operad
are the same space of coefficients. -/
def rectHomeomorph (n : ℕ) : RectMap n ≃ₜ RectEmb n where
  toFun ρ := ⟨ρ.1, ρ.scale_pos, fun x hx => (mem_cube_iff_mem_openCube _).1
    (ρ.affine_mem_cube ((mem_cube_iff_mem_openCube x).2 hx))⟩
  invFun c := RectMap.ofBounds c.scale c.shift c.scale_pos fun y i =>
    (mem_cube_iff_mem_openCube _).2 (c.toFun_mem ((mem_cube_iff_mem_openCube _).1 y.2)) i
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem image_rectHomeomorph (ρ : RectMap n) :
    (rectHomeomorph n ρ).image = Subtype.val '' Set.range ρ.apply := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨x, (mem_cube_iff_mem_openCube x).2 hx⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y.1, (mem_cube_iff_mem_openCube y.1).1 y.2, rfl⟩

/-- The rectilinear map on the cube `c` of a rectilinear embedding of cubes in the cube, read
off from the image of the centre and from the end of the path there. -/
def coeff {k : ℕ} (ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1)) (c : Fin k) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  ((ε.path ((c, Cube.const 0 (by norm_num)), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ => 1),
    (ε.map (c, Cube.const 0 (by norm_num))).2.1)

theorem continuous_coeff {k : ℕ} (c : Fin k) :
    Continuous fun ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) => coeff ε c :=
  ((continuous_eval_const (fun _ : Fin n => (1 : ℝ))).comp (Units.continuous_val.comp
      ((continuous_eval_const _).comp (Emb1.continuous_path _ _)))).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp
      ((continuous_eval_const _).comp (Emb1.continuous_map _ _))))

theorem coeff_ofRectFamily {k : ℕ} (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ)) (c : Fin k) :
    coeff (Emb1.ofRectFamily ρ h) c = (ρ c).1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (RectMap.twist_apply_one (ρ c) _ i).trans (mul_one _)
  · change (ρ c).scale i * 0 + (ρ c).shift i = _
    rw [mul_zero, zero_add]
    rfl

theorem coeff_mem {k : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect})
    (c : Fin k) (i : Fin n) :
    0 < (coeff ε.1 c).1 i ∧ |(coeff ε.1 c).2 i| + (coeff ε.1 c).1 i ≤ 1 := by
  obtain ⟨ρ, h, he⟩ := Emb1.exists_eq_ofRectFamily ε.1 ε.2
  rw [he, coeff_ofRectFamily]
  exact (ρ c).2 i

theorem injective_rectMap_of_hom {k : ℕ}
    (f : {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0}) (c : Fin k → RectEmb n)
    (hc : ∀ i, f.1.1 i = Sum.inr ⟨0, c i⟩) :
    Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1))
      fun i => (rectHomeomorph n).symm (c i)) := by
  rintro ⟨i, y⟩ ⟨i', y'⟩ h
  by_cases hi : i = i'
  · subst hi
    exact congrArg (Prod.mk i) (RectMap.apply_injective _ (congrArg Prod.snd h))
  · exfalso
    have hd := f.1.2 i i' 0 (c i) (c i') hi (hc i) (hc i')
    exact Set.disjoint_left.1 hd ⟨y.1, (mem_cube_iff_mem_openCube _).1 y.2, rfl⟩
      ⟨y'.1, (mem_cube_iff_mem_openCube _).1 y'.2,
        (congrArg (fun z : Fin 1 × Cube n => z.2.1) h).symm⟩

/-- The slot of an active morphism to `⟨1⟩`, as a rectilinear embedding. -/
def activeSlot {k : ℕ} (f : {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0}) (i : Fin k) :
    RectEmb n :=
  Sum.elim (fun _ => RectEmb.id n) (fun s => s.2) (f.1.1 i)

theorem activeSlot_spec {k : ℕ} (f : {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0})
    (i : Fin k) : f.1.1 i = Sum.inr ⟨0, activeSlot f i⟩ := by
  rcases hs : f.1.1 i with u | ⟨j, c⟩
  · have h := f.2 i
    rw [CubeFam.Hom.index, hs] at h
    exact absurd h.symm (Option.some_ne_none _)
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [activeSlot, hs]
    rfl

/-- The rectilinear map on the cube `c` of a rectilinear embedding of cubes in the cube. -/
def rectCoeff {k : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect})
    (c : Fin k) : RectMap n :=
  ⟨coeff ε.1 c, coeff_mem ε c⟩

theorem rectCoeff_ofRectFamily {k : ℕ} (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ)) (c : Fin k) :
    rectCoeff ⟨Emb1.ofRectFamily ρ h, Emb1.isRect_ofRectFamily ρ h⟩ c = ρ c :=
  Subtype.ext (coeff_ofRectFamily ρ h c)

theorem rectCoeff_eq {k : ℕ} {ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect}}
    {ρ : Fin k → RectMap n} {h : Function.Injective (rectMap (fun _ : Fin k => (0 : Fin 1)) ρ)}
    (he : ε.1 = Emb1.ofRectFamily ρ h) (c : Fin k) : rectCoeff ε c = ρ c := by
  obtain rfl : ε = ⟨Emb1.ofRectFamily ρ h, Emb1.isRect_ofRectFamily ρ h⟩ := Subtype.ext he
  exact rectCoeff_ofRectFamily ρ h c

theorem continuous_rectCoeff {k : ℕ} (c : Fin k) :
    Continuous fun ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect} =>
      rectCoeff ε c :=
  ((continuous_coeff c).comp continuous_subtype_val).subtype_mk _

/-- The active morphism of a rectilinear embedding of cubes in the cube. -/
def toActive {k : ℕ} (ε : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect}) :
    {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0} :=
  ⟨⟨fun c => Sum.inr ⟨0, rectHomeomorph n (rectCoeff ε c)⟩, fun c c' j r r' hne h h' => by
      obtain ⟨ρ, hρ, he⟩ := Emb1.exists_eq_ofRectFamily ε.1 ε.2
      obtain rfl : rectHomeomorph n (rectCoeff ε c) = r :=
        congrArg (fun s : Σ _ : Fin 1, RectEmb n => s.2) (Sum.inr.inj h)
      obtain rfl : rectHomeomorph n (rectCoeff ε c') = r' :=
        congrArg (fun s : Σ _ : Fin 1, RectEmb n => s.2) (Sum.inr.inj h')
      rw [rectCoeff_eq he, rectCoeff_eq he, image_rectHomeomorph, image_rectHomeomorph]
      refine (Set.disjoint_image_iff Subtype.val_injective).2 (Set.disjoint_left.2 ?_)
      rintro _ ⟨y, rfl⟩ ⟨y', hy'⟩
      exact hne (congrArg Prod.fst (hρ (a₁ := (c, y)) (a₂ := (c', y'))
        (Prod.ext rfl hy'.symm)))⟩,
    fun _ => rfl⟩

/-- The rectilinear embedding of cubes in the cube of an active morphism. -/
def ofActive {k : ℕ} (f : {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0}) :
    {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect} :=
  ⟨Emb1.ofRectFamily (fun i => (rectHomeomorph n).symm (activeSlot f i))
      (injective_rectMap_of_hom f _ (activeSlot_spec f)),
    Emb1.isRect_ofRectFamily _ _⟩

theorem continuous_toActive {k : ℕ} :
    Continuous (toActive : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect} → _) :=
  Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun c =>
    show Continuous fun ε => (Sum.inr ⟨(0 : Fin 1), rectHomeomorph n (rectCoeff ε c)⟩ :
        CubeFam.Slot n 1) from
      continuous_inr.comp (continuous_sigmaMk.comp
        ((rectHomeomorph n).continuous.comp (continuous_rectCoeff c)))) _) _

theorem continuous_ofActive {k : ℕ} :
    Continuous (ofActive : {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0} → _) := by
  refine Continuous.subtype_mk (Emb1.continuous_ofRectFamily _ (fun c => ?_) _) _
  have h : Continuous (Sum.elim (fun _ : PUnit.{1} => RectEmb.id n)
      fun s : Σ _ : Fin 1, RectEmb n => s.2) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ => continuous_id⟩
  have h1 : Continuous fun f : {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0} => f.1.1 c :=
    (continuous_apply c).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact (rectHomeomorph n).symm.continuous.comp (h.comp h1)

/-- The rectilinear embeddings of `k` cubes in one cube, with their paths, are the active
morphisms from `⟨k⟩` to `⟨1⟩` of the little cubes operad, as spaces. -/
def rectHomeomorphCubeFam (n k : ℕ) :
    {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect} ≃ₜ
      {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0} where
  toFun := toActive
  invFun := ofActive
  left_inv ε := by
    obtain ⟨ρ, h, he⟩ := Emb1.exists_eq_ofRectFamily ε.1 ε.2
    refine Subtype.ext (Eq.trans (Emb1.ofRectFamily_congr
      (injective_rectMap_of_hom (toActive ε) _ (activeSlot_spec _)) h (funext fun c => ?_)) he.symm)
    exact ((rectHomeomorph n).symm_apply_apply _).trans (rectCoeff_eq he c)
  right_inv f := Subtype.ext (Subtype.ext (funext fun c => by
    refine Eq.trans ?_ (activeSlot_spec f c).symm
    refine congrArg Sum.inr (congrArg (Sigma.mk 0) ?_)
    exact (congrArg (rectHomeomorph n) (rectCoeff_ofRectFamily _ _ c)).trans
      ((rectHomeomorph n).apply_symm_apply _)))
  continuous_toFun := continuous_toActive
  continuous_invFun := continuous_ofActive

end FactorizationHomology
