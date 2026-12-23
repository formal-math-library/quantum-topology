/-
The functor to which a map from surfaces to `PrOp k` sends an embedding of planes.
-/
import Canon.FactorizationHomology.Insertion
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.InsertionCells
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates

/-!
# The image of an embedding of planes

Let `𝔽` be a map from the ∞-category of surfaces to `PrTensor.PrOp k`, and let `e` be an
embedding of `n` planes in a surface `S`.

* `FactorizationHomology.SendsPlanesTo.app_pt`, `FactorizationHomology.SendsPlanesTo.app_vertex`:
  the values of `𝔽` on `S` and on the family of `n` planes.
* `FactorizationHomology.SendsPlanesTo.eq`: the functor to which `𝔽` sends `e` is unique.
* `FactorizationHomology.SendsPlanesTo.sendsEmptyTo`: for no plane it is the object to which
  `𝔽` sends the embedding of the empty surface.
* `FactorizationHomology.exists_sendsPlanesTo`: existence, when the value of `𝔽` on the family
  of `n` planes is a family of copies of one category.
* `FactorizationHomology.nonempty_iso_of_sendsPlanesTo_comp`: naturality in `S`.
* `FactorizationHomology.sendsPlanesTo_id`: the identity embedding of one plane.
* `FactorizationHomology.sendsPlanesTo_const_iff`,
  `FactorizationHomology.sendsPlanesTo_zeroAlgebra`: constant maps and the zero algebra.
* `FactorizationHomology.not_sendsPlanesTo_of_eq`: overlapping discs.
* `FactorizationHomology.SendsPlaneProjectionsTo.app_vertex`,
  `FactorizationHomology.sendsPlaneProjectionsTo_one`,
  `FactorizationHomology.sendsPlaneProjectionsTo_zeroAlgebra`: the projections of the family of
  `n` planes: the value on the family, one plane, the zero algebra.
* `FactorizationHomology.nonempty_iso_of_sendsPlanesTo_perm`: permuting the planes permutes the
  variables of the functor.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace FactorizationHomology

open PrTensor

variable {k : Type w} [CommRing k] {s : Bool} {𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k}
  {n : ℕ} {S T : Surface.{w+1} s} {e : Fin n → (Surface.plane.{w+1} s ⟶ S)}
  {A M N : Pr.{w, w, w+1} k} {G : (Fin n → A.carrier) ⥤ M.carrier}

/-- The value of `𝔽` on `S` is `M` when `𝔽` sends an embedding of planes in `S` to a functor
with values in `M`. -/
theorem SendsPlanesTo.app_pt (h : SendsPlanesTo 𝔽 e A M G) :
    𝔽.app _ (Mfld2Op.pt S) = PrOp.pt M := by
  obtain ⟨he, hG, h⟩ := h
  have h₀ := congrArg ((PrOp.{w} k).δ 0) h
  rw [PrOp.δ_zero_edge, ← SSet.δ_naturality_apply] at h₀
  refine Eq.trans (congrArg (𝔽.app (op ⦋0⦌)) ?_) h₀
  exact (OperadicNerve.pt_eq_vertex _).trans (OperadicNerve.δ_zero_edge _).symm

/-- The value of `𝔽` on the family of `n` planes is the family of `n` copies of `A` when `𝔽`
sends an embedding of `n` planes to a functor of `n` variables in `A`. -/
theorem SendsPlanesTo.app_vertex (h : SendsPlanesTo 𝔽 e A M G) :
    𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies (Surface.forget.{w+1} s)
      (Surface.continuous_comp.{w+1} s) n (Surface.plane s))) =
      PrOp.vertex (PrOp.Fam.of fun _ : Fin n => A) := by
  obtain ⟨he, hG, h⟩ := h
  have h₁ := congrArg ((PrOp.{w} k).δ 1) h
  rw [PrOp.δ_one_edge, ← SSet.δ_naturality_apply] at h₁
  refine Eq.trans (congrArg (𝔽.app (op ⦋0⦌)) ?_) h₁
  exact (OperadicNerve.δ_one_edge _).symm

/-- The functor to which `𝔽` sends an embedding of planes is unique. -/
theorem SendsPlanesTo.eq {G' : (Fin n → A.carrier) ⥤ M.carrier} (h : SendsPlanesTo 𝔽 e A M G)
    (h' : SendsPlanesTo 𝔽 e A M G') : G = G' := by
  obtain ⟨he, hG, h⟩ := h
  obtain ⟨he', hG', h'⟩ := h'
  exact congrArg PrOp.Fam.Hom.multi (PrOp.edge_injective (h.symm.trans h'))

/-- For no plane: if `𝔽` sends the embedding of no plane in `S` to the functor `G` of no
variable, then it sends the embedding of the empty surface in `S` to the object of `G`. -/
theorem SendsPlanesTo.sendsEmptyTo {e : Fin 0 → (Surface.plane.{w+1} s ⟶ S)}
    {G : (Fin 0 → A.carrier) ⥤ M.carrier} (h : SendsPlanesTo 𝔽 e A M G) :
    SendsEmptyTo 𝔽 S M (G.obj fun i => i.elim0) := by
  obtain ⟨he, hG, h⟩ := h
  refine Eq.trans (congrArg (𝔽.app _) ?_) (h.trans ?_)
  · exact (OperadicNerve.edge_eq_edge_ofEmpty
      (congrArg (Sigma.mk 0) (funext fun i => i.elim0)) (Mfld2Op.planesHom e he)).symm
  · exact PrOp.edge_ofMulti_eq_edge_ofObj
      (congrArg (Sigma.mk 0) (funext fun i => i.elim0)) G hG _

/-- Let `𝔽` be a map over the nerve of pointed finite sets whose value on the family of `n`
planes is the family of `n` copies of `A`.  Then `𝔽` sends every embedding of `n` planes in a
surface `S` to a functor of `n` variables in `A`. -/
theorem exists_sendsPlanesTo (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w+1} s).2)
    (e : Fin n → (Surface.plane.{w+1} s ⟶ S))
    (he : ∀ i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (e i)))
      (Set.range (Surface.Hom.toContinuousMap (e j))))
    (hv : 𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies (Surface.forget.{w+1} s)
      (Surface.continuous_comp.{w+1} s) n (Surface.plane s))) =
        PrOp.vertex (PrOp.Fam.of fun _ : Fin n => A)) :
    ∃ (M : Pr.{w, w, w+1} k) (G : (Fin n → A.carrier) ⥤ M.carrier), SendsPlanesTo 𝔽 e A M G := by
  let E := OperadicNerve.edge (Mfld2Op.planesHom e he)
  have h1 : (PrOp.{w} k).δ 1 (𝔽.app _ E) = PrOp.vertex (PrOp.Fam.of fun _ : Fin n => A) :=
    (δ_one_app_edge 𝔽 _).trans hv
  obtain ⟨N, h0⟩ : ∃ N : Pr.{w, w, w+1} k,
      (PrOp.{w} k).δ 0 (𝔽.app _ E) = PrOp.vertex (PrOp.Fam.single N) := by
    obtain ⟨N, hN⟩ := PrOp.exists_eq_vertex_single_of_proj_app_eq
      (𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.singleObj _ _ S)))
      ((proj_app_app h𝔽 _).trans (OperadicNerve.proj_app_vertex _))
    exact ⟨N, (δ_zero_app_edge 𝔽 _).trans hN⟩
  have hp : (PrOp.proj k).app (op ⦋1⦌) (𝔽.app _ E) = _ :=
    (proj_app_app h𝔽 _).trans (OperadicNerve.proj_app_edge (Mfld2Op.planesHom e he))
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), PrOp.edge f = 𝔽.app _ E :=
    ⟨_, _, PrOp.hom _, PrOp.edge_hom _⟩
  rw [← hf, PrOp.δ_one_edge] at h1
  rw [← hf, PrOp.δ_zero_edge] at h0
  obtain rfl : X = PrOp.Fam.of fun _ : Fin n => A := PrOp.vertex_injective h1
  obtain rfl : Y = PrOp.Fam.single N := PrOp.vertex_injective h0
  rw [← hf, PrOp.proj_app_edge] at hp
  have hidx : ∀ i, PrOp.Fam.Hom.index f i = some 0 := fun i => congrFun (eq_of_mk₁_eq hp) i
  exact ⟨N, PrOp.Fam.Hom.multi f, he, PrOp.Fam.Hom.isCocontinuousMultilinear_multi f hidx,
    hf.symm.trans (congrArg PrOp.edge (PrOp.Fam.Hom.ofMulti_multi f hidx).symm)⟩

/-- **Naturality.**  Let `𝔽` send the embedding of `n` planes with components `e i` in `S` to
the functor `G`, an embedding `j` of `S` in `T` to the morphism `J`, and the composite
embedding of the `n` planes in `T` to the functor `G'`.  Then `G'` is isomorphic to `G`
followed by the functor of `J`. -/
theorem nonempty_iso_of_sendsPlanesTo_comp {G' : (Fin n → A.carrier) ⥤ N.carrier}
    (j : S ⟶ T) (J : PrOp.Fam.single M ⟶ PrOp.Fam.single N)
    (hj : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.singleHom j)) = PrOp.edge J)
    (h : SendsPlanesTo 𝔽 e A M G) (h' : SendsPlanesTo 𝔽 (fun i => e i ≫ j) A N G') :
    Nonempty (G ⋙ PrOp.Fam.Hom.toFunctor J ≅ G') := by
  obtain ⟨he, hG, h⟩ := h
  obtain ⟨he', hG', h'⟩ := h'
  obtain ⟨ε⟩ := nonempty_iso_of_app_edge_comp (Mfld2Op.planesHom e he) (Mfld2Op.singleHom j)
    _ J _ h hj h'
  exact ⟨(Functor.isoWhiskerRight ε (Pi.eval (fun _ : Fin 1 => N.carrier) 0)).symm⟩

/-- **The identity embedding.**  If the value of `𝔽` on the plane is `A`, then `𝔽` sends the
identity embedding of one plane in the plane to the identity functor of `A`, seen as the
functor of one variable `(V) ↦ V`. -/
theorem sendsPlanesTo_id (hA : 𝔽.app _ (Mfld2Op.pt (Surface.plane.{w+1} s)) = PrOp.pt A) :
    SendsPlanesTo 𝔽 (fun _ : Fin 1 => 𝟙 (Surface.plane.{w+1} s)) A A
      (Pi.eval (fun _ : Fin 1 => A.carrier) 0) := by
  have he : ∀ i j : Fin 1, i ≠ j →
      Disjoint (Set.range (Surface.Hom.toContinuousMap (𝟙 (Surface.plane.{w+1} s))))
        (Set.range (Surface.Hom.toContinuousMap (𝟙 (Surface.plane.{w+1} s)))) :=
    fun i j h => absurd (Subsingleton.elim i j) h
  refine ⟨he, PrOp.isCocontinuousMultilinear_eval A, ?_⟩
  have h1 : Mfld2Op.planesHom (fun _ : Fin 1 => 𝟙 (Surface.plane.{w+1} s)) he = 𝟙 _ :=
    OperadicNerve.Fam.Hom.ofCopies_congr (funext fun i => Subsingleton.elim _ _) rfl _ _
      (fun _ => Surface.Hom.injective _) (fun i j h _ => he i j h)
  have h2 : 𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies (Surface.forget.{w+1} s)
      (Surface.continuous_comp.{w+1} s) 1 (Surface.plane s))) =
        PrOp.vertex (PrOp.Fam.single A) := hA.trans (PrOp.pt_eq_vertex A)
  have h3 : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.planesHom
      (fun _ : Fin 1 => 𝟙 (Surface.plane.{w+1} s)) he)) =
        (PrOp.{w} k).σ 0 (𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies
          (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) 1 (Surface.plane s)))) :=
    (congrArg (𝔽.app _) ((congrArg OperadicNerve.edge h1).trans
      (OperadicNerve.σ_zero_vertex _).symm)).trans (SSet.σ_naturality_apply 𝔽 0 _)
  refine h3.trans ?_
  rw [h2, PrOp.σ_zero_vertex]
  exact congrArg PrOp.edge (PrOp.Fam.Hom.ofMulti_eval A).symm

/-- The map that is constant at a category `C` sends an embedding of one plane to the identity
functor of `C`, seen as the functor of one variable `(V) ↦ V`, and to no other functor. -/
theorem sendsPlanesTo_const_iff (C : Pr.{w, w, w+1} k) (e : Fin 1 → (Surface.plane.{w+1} s ⟶ S))
    (G : (Fin 1 → C.carrier) ⥤ C.carrier) :
    SendsPlanesTo (SSet.const (PrOp.pt C) : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k) e C C G ↔
      G = Pi.eval (fun _ : Fin 1 => C.carrier) 0 := by
  have h₀ : SendsPlanesTo (SSet.const (PrOp.pt C) : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k) e C C
      (Pi.eval (fun _ : Fin 1 => C.carrier) 0) :=
    ⟨fun i j h => absurd (Subsingleton.elim i j) h, PrOp.isCocontinuousMultilinear_eval C,
      (const_app_edge C _).trans (congrArg PrOp.edge (PrOp.Fam.Hom.ofMulti_eval C).symm)⟩
  exact ⟨fun h => h.eq h₀, fun h => h ▸ h₀⟩

/-- The zero algebra sends every embedding of `n` planes in a surface to the functor of `n`
variables from the zero category to the zero category. -/
theorem sendsPlanesTo_zeroAlgebra (k : Type w) [CommRing k] (s : Bool) {n : ℕ}
    {S : Surface.{w+1} s} (e : Fin n → (Surface.plane.{w+1} s ⟶ S))
    (he : ∀ i j, i ≠ j → Disjoint (Set.range (Surface.Hom.toContinuousMap (e i)))
      (Set.range (Surface.Hom.toContinuousMap (e j))))
    (G : (Fin n → (PrCat.zero.{w} k).carrier) ⥤ (PrCat.zero.{w} k).carrier) :
    SendsPlanesTo (zeroAlgebra k s) e (PrCat.zero k) (PrCat.zero k) G :=
  ⟨he, isCocontinuousMultilinear_zero k G,
    zeroAlgebra_app_edge k s (Mfld2Op.planesHom e he) _ (funext fun _ => rfl)⟩

/-- Two discs that overlap are not an embedding of a disjoint union: if two of the embeddings
are equal, `𝔽` sends them to no functor. -/
theorem not_sendsPlanesTo_of_eq {i j : Fin n} (hij : i ≠ j) (h : e i = e j) :
    ¬ SendsPlanesTo 𝔽 e A M G := by
  rintro ⟨he, -, -⟩
  obtain ⟨x⟩ := Surface.nonempty_plane.{w+1} s
  have hd := he i j hij
  rw [h] at hd
  exact Set.disjoint_left.1 hd ⟨x, rfl⟩ ⟨x, rfl⟩

/-- If `𝔽` sends the projections of `n` planes to the projections of `n` copies of `A` and
`n ≥ 1`, then the value of `𝔽` on the family of `n` planes is the family of `n` copies of
`A`. -/
theorem SendsPlaneProjectionsTo.app_vertex (h : SendsPlaneProjectionsTo 𝔽 n A) (i : Fin n) :
    𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies (Surface.forget.{w+1} s)
      (Surface.continuous_comp.{w+1} s) n (Surface.plane s))) =
      PrOp.vertex (PrOp.Fam.of fun _ : Fin n => A) := by
  have h₁ := congrArg ((PrOp.{w} k).δ 1) (h i)
  rw [PrOp.δ_one_edge, ← SSet.δ_naturality_apply] at h₁
  refine Eq.trans (congrArg (𝔽.app (op ⦋0⦌)) ?_) h₁
  exact (OperadicNerve.δ_one_edge _).symm

/-- **One plane.**  If the value of `𝔽` on the plane is `A`, then `𝔽` sends the projection of
the family of one plane, the identity, to the projection of the family of one copy of `A`. -/
theorem sendsPlaneProjectionsTo_one
    (hA : 𝔽.app _ (Mfld2Op.pt (Surface.plane.{w+1} s)) = PrOp.pt A) :
    SendsPlaneProjectionsTo 𝔽 1 A := by
  intro i
  have h2 : 𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies (Surface.forget.{w+1} s)
      (Surface.continuous_comp.{w+1} s) 1 (Surface.plane s))) =
        PrOp.vertex (PrOp.Fam.single A) := hA.trans (PrOp.pt_eq_vertex A)
  have h3 : 𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberHom
      (OperadicNerve.Fam.copies (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) 1
        (Surface.plane s)) i)) =
        (PrOp.{w} k).σ 0 (𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.copies
          (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) 1 (Surface.plane s)))) :=
    (congrArg (𝔽.app _) ((congrArg OperadicNerve.edge
      (OperadicNerve.Fam.memberHom_copies_one _ i)).trans
        (OperadicNerve.σ_zero_vertex _).symm)).trans (SSet.σ_naturality_apply 𝔽 0 _)
  refine h3.trans ?_
  rw [h2, PrOp.σ_zero_vertex]
  exact congrArg PrOp.edge (PrOp.Fam.Hom.proj_single A i).symm

/-- The zero algebra sends the projections of `n` planes to the projections of `n` copies of
the zero category. -/
theorem sendsPlaneProjectionsTo_zeroAlgebra (k : Type w) [CommRing k] (s : Bool) (n : ℕ) :
    SendsPlaneProjectionsTo (zeroAlgebra k s) n (PrCat.zero.{w} k) :=
  fun i => zeroAlgebra_app_edge_memberHom k s n i

/-- **Permuting the discs.**  Let `𝔽` send the projections of `n` planes to the projections of
`n` copies of `A`, the embedding of `n` planes with components `e i` to the functor `G`, and
the embedding with the components `e (σ i)`, for a permutation `σ`, to the functor `G'`.  Then
`G'` is isomorphic to `G` after the permutation of the variables: `G' (V)` is `G (W)` with
`W_{σ i} = V_i`. -/
theorem nonempty_iso_of_sendsPlanesTo_perm {G' : (Fin n → A.carrier) ⥤ M.carrier}
    (hproj : SendsPlaneProjectionsTo 𝔽 n A) (σ : Equiv.Perm (Fin n))
    (h : SendsPlanesTo 𝔽 e A M G) (h' : SendsPlanesTo 𝔽 (fun i => e (σ i)) A M G') :
    Nonempty (G' ≅ Pi.comap (fun _ : Fin n => A.carrier) σ.symm ⋙ G) := by
  have hv := h.app_vertex
  obtain ⟨he, hG, h⟩ := h
  obtain ⟨he', hG', h'⟩ := h'
  have hcomp : Mfld2Op.permHom (Surface.plane.{w+1} s) σ ≫ Mfld2Op.planesHom e he =
      Mfld2Op.planesHom (fun i => e (σ i)) he' := by
    refine Subtype.ext (funext fun i => ?_)
    refine (OperadicNerve.Fam.compComponent_inr_of_eq_inr
      (X := OperadicNerve.Fam.copies (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s)
        n (Surface.plane s))
      (Y := OperadicNerve.Fam.copies (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s)
        n (Surface.plane s))
      (Z := OperadicNerve.Fam.singleObj (Surface.forget.{w+1} s)
        (Surface.continuous_comp.{w+1} s) S)
      (i := i) (j := σ i) (𝟙 (Surface.plane s)) (G := (Mfld2Op.planesHom e he).1) (m := 0)
      (g := e (σ i)) rfl).trans ?_
    rw [Category.id_comp]
    rfl
  obtain ⟨X, Y, T, hT⟩ : ∃ (X Y : PrOp.Fam.{w} k) (T : X ⟶ Y),
      PrOp.edge T = 𝔽.app _ (OperadicNerve.edge (Mfld2Op.permHom (Surface.plane.{w+1} s) σ)) :=
    ⟨_, _, PrOp.hom _, PrOp.edge_hom _⟩
  have h1 := (congrArg ((PrOp.{w} k).δ 1) hT).trans ((δ_one_app_edge 𝔽 _).trans hv)
  have h0 := (congrArg ((PrOp.{w} k).δ 0) hT).trans ((δ_zero_app_edge 𝔽 _).trans hv)
  rw [PrOp.δ_one_edge] at h1
  rw [PrOp.δ_zero_edge] at h0
  obtain rfl : X = PrOp.Fam.of fun _ : Fin n => A := PrOp.vertex_injective h1
  obtain rfl : Y = PrOp.Fam.of fun _ : Fin n => A := PrOp.vertex_injective h0
  obtain ⟨ε⟩ := nonempty_iso_of_app_edge_comp (Mfld2Op.permHom (Surface.plane.{w+1} s) σ)
    (Mfld2Op.planesHom e he) T _ _ hT.symm h (by rw [hcomp]; exact h')
  obtain ⟨τ⟩ := nonempty_functor_iso_comap_of_app_edge_permHom hproj σ T hT.symm
  exact ⟨Functor.isoWhiskerRight ε (Pi.eval (fun _ : Fin 1 => M.carrier) 0) ≪≫
    Functor.isoWhiskerRight τ G⟩

end FactorizationHomology
