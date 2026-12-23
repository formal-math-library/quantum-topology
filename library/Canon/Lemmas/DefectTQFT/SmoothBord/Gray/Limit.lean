/-
Spheres with smooth strata and the complexes that triangulate them.
-/
import Canon.Lemmas.DefectTQFT.Gray.SphereTransition
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.MatchedValues
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.Spheres
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoTriangulation

/-!
# Spheres with smooth strata and the complexes that triangulate them

Two drawings of one sphere with smooth strata are joined by a cylinder that triangulates the
identity of the sphere.  So there is one cylinder between two spheres with smooth strata, and the
compatible families of vectors on these spheres are those on the triangulated ones.

## Main definitions

* `DefectTQFT.smoothLimitEquiv`: the 3-morphisms of a theory on manifolds with smooth strata are
  those of the theory on complexes to which it restricts.

## Main results

* `DefectTQFT.SmoothSphere.Drawing.triangulates_id`: the cylinder between two drawings of a sphere.
* `DefectTQFT.SmoothSphere.IsTransition.triangulates`: the cylinders between drawings of two spheres
  triangulate that between the spheres.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

open StratifiedComplex TensorValue

universe v u

variable {D : DefectData.{u} 3} {F : (adjacencyLevel.{u} 3).Maps D.Label}

/-- Let two morphisms of complexes be drawn in one picture with the same incoming end.  The second
triangulates what the first one does if its outgoing end sits at the same places. -/
theorem Triangulates.of_isPicturedHom {M N N' : DefectObj D} {X Y : DecoratedClosed F}
    {a : Triangulation M X} {b : Triangulation N Y} {b' : Triangulation N' Y} {f : M ⟶ N}
    {f' : M ⟶ N'} {g : X ⟶ Y} {Z : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
    {ρ : M.complex.Space → Fin 3 → ℝ} {σ : N.complex.Space → Fin 3 → ℝ}
    {σ' : N'.complex.Space → Fin 3 → ℝ} (h : Triangulates a b f g) (hf : IsPicturedHom f Z μ ρ σ)
    (hf' : IsPicturedHom f' Z μ ρ σ') (hσ : ∀ y, σ (b.1.symm (b'.1 y)) = σ' y) :
    Triangulates a b' f' g := by
  obtain ⟨V, B, k, rfl, rfl, hk⟩ := h
  obtain ⟨W, hW, C, hi, ho⟩ := hf
  obtain ⟨W', rfl, C', hi', ho'⟩ := hf'
  obtain ⟨l, hl⟩ := hk.of_isoRelEnds B.mem_stratum
    (DefectBordism.equivalent_iff_isoRelEnds.1 (DefectBordism.toHom_eq_toHom_iff.1 hW.symm))
  obtain ⟨e, he⟩ := C.exists_iso C'
  have key : ∀ (x : W.complex.Space) (y : W'.complex.Space),
      (C.toHomeomorph x).1 = (C'.toHomeomorph y).1 → e.toHomeomorph x = y := fun x y h =>
    C'.toHomeomorph.injective (Subtype.ext ((he x).trans h))
  refine ⟨W', B, e.symm.toHomeomorph.trans l, rfl, rfl,
    hl.toIsLabelledTriangulation.trans_iso (fun x => ⟨_, rfl, B.mem_stratum x⟩) e.symm,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨y, hy⟩ := W'.hasEnds.exists_inPoint x
    rw [← hy]
    exact congrArg Subtype.val (key _ _ ((hi x _ (hl.symm_in x)).trans (hi' x y hy).symm))
  · obtain ⟨z, hz⟩ := W'.hasEnds.exists_outPoint y
    rw [← hz]
    refine congrArg Subtype.val (key _ _ ?_)
    have := hl.symm_out (b.1.symm (b'.1 y))
    rw [Homeomorph.apply_symm_apply] at this
    exact (ho _ _ this).trans ((hσ y).trans (ho' y z hz).symm)

variable {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {a b : A.data.D3} {f g : SurfaceWord A.data a b} {glyph : Glyph A G} {X X' : StepSequence G f g}

namespace SmoothSphere

variable {S S' : SmoothSphere F glyph X X'}

/-- The cylinder between two drawings of one sphere triangulates the identity of the sphere. -/
theorem Drawing.triangulates_id {r r' : S.Drawing} {t : r.1.obj ⟶ r'.1.obj}
    (ht : r.1.IsTransition r'.1 t) : Triangulates r.mark r'.mark t (𝟙 S.surface) := by
  obtain ⟨δ, Z, μ, ρ, hn, hb⟩ := exists_isNormal_id_sphere r.1.isLineOrTurn X X' r.1.chart
  have hn' := ht.isSphereTransfer _ δ Z μ ρ hn hb
  rw [Category.id_comp] at hn'
  exact (Triangulates.id r.mark).of_isPicturedHom hn.pictured hn'.pictured fun y => by
    simp [Drawing.mark]

/-- Whatever drawings of two spheres are taken, the cylinder between them triangulates that between
the spheres. -/
theorem IsTransition.triangulates {h : S.surface ⟶ S'.surface} (hh : S.IsTransition S' h)
    {r : S.Drawing} {r' : S'.Drawing} {t : r.1.obj ⟶ r'.1.obj} (ht : r.1.IsTransition r'.1 t) :
    Triangulates r.mark r'.mark t h := by
  obtain ⟨s, s', u, hu, huh⟩ := hh
  have hs := r.1.isTransition_transition s.1
  have hs' := s'.1.isTransition_transition r'.1
  have := (Drawing.triangulates_id hs).comp (huh.comp (Drawing.triangulates_id hs'))
  rwa [Category.comp_id, Category.id_comp, (hs.trans (hu.trans hs')).unique ht] at this

/-- A chart read in another parametrisation. -/
private theorem trans_symm_trans {P Q R : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] (m : P ≃ₜ Q) (c : P ≃ₜ R) : c.trans (m.symm.trans c).symm = m :=
  Homeomorph.ext fun x => congrArg m (c.symm_apply_apply x)

variable (H : TriangulationsMatch D F)

/-- The sphere with smooth strata that a sphere of complexes triangulates. -/
def ofDiagram (r : SphereDiagram glyph X X') : SmoothSphere F glyph X X' where
  surface := H.matching.functor.obj r.obj
  chart := (H.matching.mark r.obj).1.symm.trans r.chart.toHomeomorph
  exists_drawing := ⟨r, (trans_symm_trans (H.matching.mark r.obj).1 r.chart.toHomeomorph).symm ▸
    (H.matching.mark r.obj).2⟩

/-- The drawing of this sphere. -/
def drawing (r : SphereDiagram glyph X X') : (ofDiagram H r).Drawing :=
  ⟨r, (trans_symm_trans (H.matching.mark r.obj).1 r.chart.toHomeomorph).symm ▸
    (H.matching.mark r.obj).2⟩

theorem mark_drawing (r : SphereDiagram glyph X X') :
    (drawing H r).mark = H.matching.mark r.obj :=
  Subtype.ext (trans_symm_trans _ _)

/-- The morphism from the sphere that a drawing gives to the sphere that is drawn. -/
def Drawing.comparison (r : S.Drawing) : H.matching.functor.obj r.1.obj ⟶ S.surface :=
  H.matching.hom (H.matching.mark r.1.obj) r.mark (𝟙 r.1.obj)

theorem Drawing.isTransition_comparison (r : S.Drawing) :
    (ofDiagram H r.1).IsTransition S (r.comparison H) :=
  ⟨drawing H r.1, r, 𝟙 _, r.1.isTransition_id,
    mark_drawing H r.1 ▸ H.matching.rel_hom (H.matching.mark r.1.obj) r.mark (𝟙 r.1.obj)⟩

/-- Two drawings of two spheres are compared along the cylinders between them. -/
theorem IsTransition.comparison_comp {h : S.surface ⟶ S'.surface} (hh : S.IsTransition S' h)
    {r : S.Drawing} {r' : S'.Drawing} {t : r.1.obj ⟶ r'.1.obj} (ht : r.1.IsTransition r'.1 t) :
    r.comparison H ≫ h = H.matching.functor.map t ≫ r'.comparison H := by
  rw [← H.matching.hom_eq (hh.triangulates ht), Drawing.comparison, Drawing.comparison]
  refine (H.matching.hom_comp _ r.mark r'.mark (𝟙 _) t).trans (Eq.trans ?_
    (H.matching.hom_comp (H.matching.mark _) (H.matching.mark _) r'.mark t (𝟙 _)).symm)
  rw [Category.id_comp, Category.comp_id]

theorem comparison_drawing (r : SphereDiagram glyph X X') :
    (drawing H r).comparison H = 𝟙 (H.matching.functor.obj r.obj) := by
  rw [Drawing.comparison, mark_drawing]
  exact H.matching.hom_id _

/-- The identity of a sphere is a cylinder. -/
theorem isTransition_id (S : SmoothSphere F glyph X X') : S.IsTransition S (𝟙 S.surface) :=
  have r : S.Drawing := ⟨_, S.exists_drawing.choose_spec⟩
  ⟨r, r, 𝟙 _, r.1.isTransition_id, Triangulates.id r.mark⟩

/-- A drawing of a sphere with smooth strata. -/
def someDrawing (S : SmoothSphere F glyph X X') : S.Drawing :=
  ⟨S.exists_drawing.choose, S.exists_drawing.choose_spec⟩

end SmoothSphere

open SmoothSphere

variable (H : TriangulationsMatch D F) {k : Type v} [Field k]
  (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) [Z.Braided]

/-- The members of a family on two drawings give compatible vectors on the spheres that are
drawn. -/
theorem map_map_comparison (ψ : threeMorphisms glyph (H.matching.functor ⋙ Z) X X')
    {S S' : SmoothSphere F glyph X X'} {h : S.surface ⟶ S'.surface} (hh : S.IsTransition S' h)
    (r : S.Drawing) (r' : S'.Drawing) : Z.map h (Z.map (r.comparison H) (ψ.1 r.1)) =
      Z.map (r'.comparison H) (ψ.1 r'.1) := by
  have ht := r.1.isTransition_transition r'.1
  refine Eq.trans ?_ (congrArg (Z.map (r'.comparison H)) (ψ.2 _ _ _ ht))
  refine (congrArg (fun e => e (ψ.1 r.1)) (Z.map_comp (r.comparison H) h)).symm.trans ?_
  rw [hh.comparison_comp H ht]
  exact congrArg (fun e => e (ψ.1 r.1)) (Z.map_comp _ (r'.comparison H))

/-- The 3-morphisms of a theory on manifolds with smooth strata are those of the theory on complexes
to which it restricts. -/
def smoothLimitEquiv (X X' : StepSequence G f g) : smoothThreeMorphisms glyph Z X X' ≃ₗ[k]
    threeMorphisms glyph (H.matching.functor ⋙ Z) X X' where
  toFun φ := ⟨fun r => φ.1 (ofDiagram H r), fun r r' t ht =>
    φ.2 (ofDiagram H r) (ofDiagram H r') _ ⟨drawing H r, drawing H r', t, ht, by
      rw [mark_drawing, mark_drawing]
      exact H.matching.rel_hom _ _ t⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨fun S => Z.map (S.someDrawing.comparison H) (ψ.1 S.someDrawing.1),
    fun S S' h hh => map_map_comparison H Z ψ hh _ _⟩
  left_inv φ := Subtype.ext (funext fun S => φ.2 _ S _ (S.someDrawing.isTransition_comparison H))
  right_inv ψ := Subtype.ext (funext fun r => by
    have e (X : DecoratedClosed F) (x : Z.obj X) : Z.map (𝟙 X) x = x := by rw [Z.map_id]; rfl
    have h := map_map_comparison H Z ψ (isTransition_id (ofDiagram H r)) (someDrawing _)
      (drawing H r)
    rw [comparison_drawing] at h
    exact (e _ _).symm.trans (h.trans (e _ _)))

/-- The member of a family on a sphere is determined by that on any drawing of the sphere. -/
theorem map_comparison_smoothLimitEquiv (φ : smoothThreeMorphisms glyph Z X X')
    {S : SmoothSphere F glyph X X'} (r : S.Drawing) :
    Z.map (r.comparison H) ((smoothLimitEquiv H Z X X' φ).1 r.1) = φ.1 S :=
  φ.2 _ S _ (r.isTransition_comparison H)

end DefectTQFT

end
