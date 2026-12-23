/-
Isotopic embeddings of planes are sent to isomorphic functors.
-/
import Canon.Lemmas.FactorizationHomology.Insertion
import Canon.Lemmas.FactorizationHomology.FramedTranslation

/-!
# Isotopies of embeddings of planes

Let `𝔽` be a map from the ∞-category of surfaces to `PrTensor.PrOp k`.  A path in a space of
morphisms of families of surfaces is a 2-simplex of the ∞-category of surfaces, and its image
under `𝔽` is an isomorphism between the functors of the images of its two ends.

* `FactorizationHomology.nonempty_iso_of_app_edge_path`: the images of two morphisms of
  families joined by a path have isomorphic functors.
* `FactorizationHomology.Mfld2Op.planesPath`: an isotopy of embeddings of `n` planes in a
  surface, as a path of morphisms of families.
* `FactorizationHomology.nonempty_iso_of_sendsPlanesTo_isotopy`: the functors to which `𝔽`
  sends two isotopic embeddings of `n` planes are isomorphic.
* `FactorizationHomology.Surface.planeTranslation_zero`,
  `FactorizationHomology.nonempty_iso_eval_of_sendsPlanesTo_planeTranslation`: the functor to
  which `𝔽` sends a translation of the framed plane is isomorphic to the identity functor.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace FactorizationHomology

open PrTensor

variable {k : Type w} [CommRing k] {s : Bool} {𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k}

/-- The images of the edges of two morphisms of families of surfaces that are joined by a path
in the space of morphisms are the edges of morphisms of families of categories whose functors
are isomorphic. -/
theorem nonempty_iso_of_app_edge_path
    {X Y : OperadicNerve.Fam (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s)}
    {f g : X ⟶ Y} (γ : Path f g) {X' Y' : PrOp.Fam.{w} k} (f' g' : X' ⟶ Y')
    (hf : 𝔽.app _ (OperadicNerve.edge f) = PrOp.edge f')
    (hg : 𝔽.app _ (OperadicNerve.edge g) = PrOp.edge g') :
    Nonempty (PrOp.Fam.Hom.functor f' ≅ PrOp.Fam.Hom.functor g') := by
  let τ : (Mfld2Op.{w+1} s).1 _⦋2⦌ := OperadicNerve.homotopy γ
  have hY : 𝔽.app _ (OperadicNerve.vertex Y) = PrOp.vertex Y' := by
    rw [← OperadicNerve.δ_zero_edge g]
    exact (SSet.δ_naturality_apply 𝔽 (0 : Fin 2) (OperadicNerve.edge g)).trans
      ((congrArg _ hg).trans (PrOp.δ_zero_edge g'))
  have h2 : (PrOp.{w} k).δ 2 (𝔽.app _ τ) = PrOp.edge g' := by
    rw [← SSet.δ_naturality_apply]
    exact (congrArg (𝔽.app _) (OperadicNerve.δ_two_homotopy γ)).trans hg
  have h0 : (PrOp.{w} k).δ 0 (𝔽.app _ τ) = PrOp.edge (𝟙 Y') := by
    rw [← SSet.δ_naturality_apply]
    refine (congrArg (𝔽.app _) (OperadicNerve.δ_zero_homotopy γ)).trans ?_
    rw [← OperadicNerve.σ_zero_vertex]
    exact (SSet.σ_naturality_apply 𝔽 (0 : Fin 1) (OperadicNerve.vertex Y)).trans
      ((congrArg _ hY).trans (PrOp.σ_zero_vertex Y'))
  have h1 : (PrOp.{w} k).δ 1 (𝔽.app _ τ) = PrOp.edge f' := by
    rw [← SSet.δ_naturality_apply]
    exact (congrArg (𝔽.app _) (OperadicNerve.δ_one_homotopy γ)).trans hf
  obtain ⟨φ⟩ := ((PrOp.exists_two_simplex_iff_comp g' (𝟙 Y') f').1 ⟨_, h2, h0, h1⟩).2
  rw [PrOp.Fam.Hom.functor_id] at φ
  exact ⟨φ ≪≫ Functor.rightUnitor _⟩

variable {n : ℕ} {S : Surface.{w+1} s}

/-- An isotopy of embeddings of `n` planes in a surface `S`, as a path in the space of
morphisms from the family of `n` planes to `S`: at every time `t` the embeddings `ε t i` of the
plane in `S` have pairwise disjoint images, and each of them depends continuously on `t`. -/
noncomputable def Mfld2Op.planesPath (ε : unitInterval → Fin n → (Surface.plane.{w+1} s ⟶ S))
    (hε : ∀ i, Continuous fun t => ε t i)
    (hd : ∀ t i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (ε t i)))
      (Set.range (Surface.Hom.toContinuousMap (ε t j)))) :
    Path (Mfld2Op.planesHom (ε 0) (hd 0)) (Mfld2Op.planesHom (ε 1) (hd 1)) where
  toFun t := Mfld2Op.planesHom (ε t) (hd t)
  continuous_toFun := OperadicNerve.Fam.Hom.continuous_ofCopies (fun _ => 0) ε
    (fun t i => Surface.Hom.injective (ε t i)) (fun t i j hij _ => hd t i j hij) hε
  source' := rfl
  target' := rfl

variable {A M : Pr.{w, w, w+1} k}

/-- **Isotopy.**  Let `ε t`, for `t` in `[0, 1]`, be embeddings of `n` planes in `S`, each
component depending continuously on `t`, the images of the components being pairwise disjoint
at every time.  If `𝔽` sends the embedding `ε 0` to the functor `G` and the embedding `ε 1` to
the functor `G'`, then `G` and `G'` are isomorphic. -/
theorem nonempty_iso_of_sendsPlanesTo_isotopy {G G' : (Fin n → A.carrier) ⥤ M.carrier}
    (ε : unitInterval → Fin n → (Surface.plane.{w+1} s ⟶ S))
    (hε : ∀ i, Continuous fun t => ε t i)
    (hd : ∀ t i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (ε t i)))
      (Set.range (Surface.Hom.toContinuousMap (ε t j))))
    (h : SendsPlanesTo 𝔽 (ε 0) A M G) (h' : SendsPlanesTo 𝔽 (ε 1) A M G') :
    Nonempty (G ≅ G') := by
  obtain ⟨he, hG, h⟩ := h
  obtain ⟨he', hG', h'⟩ := h'
  obtain ⟨φ⟩ := nonempty_iso_of_app_edge_path (Mfld2Op.planesPath ε hε hd) _ _ h h'
  exact ⟨Functor.isoWhiskerRight φ (Pi.eval (fun _ : Fin 1 => M.carrier) 0)⟩

/-- The translation of the framed plane by the zero vector is the identity. -/
theorem Surface.planeTranslation_zero :
    Surface.planeTranslation.{w} 0 = 𝟙 (Surface.plane.{w} true) :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun x =>
    (congrArg ModelDisk.ofPlane (add_zero (ModelDisk.toPlane x))).trans
      (ModelDisk.ofPlane_toPlane x)) rfl)

/-- **Translations.**  If the value of `𝔽` on the framed plane is `A`, and `𝔽` sends the
translation of the plane by a vector `c`, an embedding of one plane in the plane, to the
functor `G`, then `G` is isomorphic to the identity functor of `A`, seen as the functor of one
variable `(V) ↦ V`: the translation is isotopic to the identity through the translations by the
vectors `t • c`. -/
theorem nonempty_iso_eval_of_sendsPlanesTo_planeTranslation
    {𝔽 : (Mfld2Op.{w+1} true).1 ⟶ PrOp.{w} k} {G : (Fin 1 → A.carrier) ⥤ A.carrier}
    (c : EuclideanSpace ℝ (Fin 2))
    (hA : 𝔽.app _ (Mfld2Op.pt (Surface.plane.{w+1} true)) = PrOp.pt A)
    (h : SendsPlanesTo 𝔽 (fun _ : Fin 1 => Surface.planeTranslation.{w+1} c) A A G) :
    Nonempty (G ≅ Pi.eval (fun _ : Fin 1 => A.carrier) 0) := by
  have h0 : SendsPlanesTo 𝔽
      (fun _ : Fin 1 => Surface.planeTranslation.{w+1} (((0 : unitInterval) : ℝ) • c)) A A
      (Pi.eval (fun _ : Fin 1 => A.carrier) 0) := by
    have e : Surface.planeTranslation.{w+1} (((0 : unitInterval) : ℝ) • c) =
        𝟙 (Surface.plane.{w+1} true) := by
      rw [Set.Icc.coe_zero, zero_smul]
      exact Surface.planeTranslation_zero
    rw [e]
    exact sendsPlanesTo_id hA
  have h1 : SendsPlanesTo 𝔽
      (fun _ : Fin 1 => Surface.planeTranslation.{w+1} (((1 : unitInterval) : ℝ) • c)) A A G := by
    rw [Set.Icc.coe_one, one_smul]
    exact h
  obtain ⟨φ⟩ := nonempty_iso_of_sendsPlanesTo_isotopy
    (fun (t : unitInterval) (_ : Fin 1) => Surface.planeTranslation.{w+1} ((t : ℝ) • c))
    (fun _ => Surface.continuous_planeTranslation.comp
      (continuous_subtype_val.smul continuous_const))
    (fun _ i j hij => absurd (Subsingleton.elim i j) hij) h0 h1
  exact ⟨φ.symm⟩

end FactorizationHomology
