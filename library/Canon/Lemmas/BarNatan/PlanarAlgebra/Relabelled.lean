/-
The planar algebra of formal complexes of cobordisms up to the order of their summands.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Independent
import Canon.Lemmas.BarNatan.PlanarAlgebra.Relabelling
import Canon.Lemmas.BarNatan.PlanarAlgebraLaws

/-!
# The planar algebra of formal complexes up to relabelling

Two formal complexes of cobordisms are relabellings of one another when they have the same summands
up to their order and isomorphisms of `Cob³` itself, with the same differentials.  The operations of
the planar arc diagrams on complexes satisfy the laws of a planar algebra up to relabelling, and not
only up to isomorphism of complexes.

## Main definitions and results

* `BarNatan.Cob3l.cobIso k`: the isomorphisms of `Cob³`, as morphisms of `Cob³/l`.
* `BarNatan.Cob3l.homMk_ne_zero`: a cobordism without closed components is not zero in `Cob³/l`.
* `BarNatan.exists_planarAlgebra_relabelled`: the planar algebra of the formal complexes up to
  relabelling.
-/

open CategoryTheory

namespace BarNatan

namespace Cob3l

section NeZero

open Finset Cobordism

variable {k : ℕ} {O O' : Smoothing k}

/-- **A cobordism without closed components is not zero in `Cob³/l`.** -/
theorem homMk_ne_zero {C : Cobordism O O'} (hC : C.closed = 0) : Cob3l.homMk C ≠ 0 := fun h => by
  obtain ⟨φ, hφ⟩ := (isLocal_closedValue (1 : ℤ) 0 (univ : Finset (Port O O'))).exists_addMonoidHom
  have h1 := hφ C
  rw [h, map_zero, closedValue_eq_prod 1 0 univ hC] at h1
  refine one_ne_zero (α := ℤ) (h1.trans (prod_eq_one fun K hK => ?_)).symm
  obtain ⟨x, -, rfl⟩ := mem_image.1 hK
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (card_ne_zero.2 ⟨x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩ :
      #{y ∈ (univ : Finset (Port O O')) | C.cls y = C.cls x} ≠ 0)
  rw [hm, componentValue_succ, one_pow]

/-- No object of `Cob³/l` is zero. -/
theorem not_isZero (X : Cob3l k) : ¬Limits.IsZero X := fun h =>
  homMk_ne_zero (C := Cobordism.id X.smoothing) rfl
    ((Cob3l.homMk_id _).trans ((Limits.IsZero.iff_id_eq_zero X).1 h))

end NeZero

/-- The isomorphisms of `Cob³` itself among the morphisms of `Cob³/l`. -/
def cobIso (k : ℕ) : MorphismProperty (Cob3l k) := fun X Y f =>
  ∃ e : Cob3.of X.smoothing ≅ Cob3.of Y.smoothing, Cob3l.homMk (Cob3.cob e.hom) = f

variable {k : ℕ}

instance : (cobIso k).IsMultiplicative where
  id_mem X := ⟨Iso.refl _, Cob3l.homMk_id _⟩
  comp_mem := by
    rintro X Y Z _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e ≪≫ e', (Cob3l.homMk_comp _ _).symm⟩

/-- The inverse of an isomorphism of `Cob³` is one. -/
theorem cobIso_inv {X Y : Cob3l k} (e : X ≅ Y) (h : cobIso k e.hom) : cobIso k e.inv := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u.symm, congrArg Iso.inv (Iso.ext hu :
    Cob3l.isoMk (Cob3.cob u.hom) (Cob3.cob u.inv) u.hom_inv_id u.inv_hom_id = e)⟩

end Cob3l

/-- The operation of a planar arc diagram takes isomorphisms of `Cob³` to isomorphisms of `Cob³`. -/
theorem ArcDiagram.cobIso_coblOp_map {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (X Y : ∀ i, Cob3l (ks i)) (f : X ⟶ Y)
    (hf : ∀ i, Cob3l.cobIso (ks i) (f i)) : Cob3l.cobIso k ((D.coblOp hD).map f) := by
  choose e he using hf
  obtain rfl : (fun i => Cob3l.homMk (Cob3.cob (e i).hom)) = f := funext he
  exact ⟨(D.cob hD).mapIso (X := fun i => Cob3.of (X i).smoothing)
    (Y := fun i => Cob3.of (Y i).smoothing) (Pi.isoMk e),
    (D.coblOp_map hD fun i => Cob3.cob (e i).hom).symm⟩

/-- **The radial diagram acts as the identity on formal complexes**, up to relabelling. -/
theorem ArcDiagram.isRelabelled_complexOperation_radial (k : ℕ)
    (h : (ArcDiagram.radial k).IsDrawable) (K : Kom (Mat_ (Cob3l k))) :
    IsRelabelled (Cob3l.cobIso k)
      (complexOperation ((ArcDiagram.radial k).coblOp h) fun _ => K) K := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := ArcDiagram.exists_radial_map_iso k
  have hF := (ArcDiagram.radial k).isSlotAdditive_coblOp h
  have hX : ∀ X : Fin 1 → Cob3l k, X = fun _ => X default := fun X =>
    funext fun i => congrArg X (Subsingleton.elim i default)
  let α : ∀ X : Fin 1 → Cob3l k, ((ArcDiagram.radial k).coblOp h).obj X ≅
      (Pi.eval (fun _ : Fin 1 => Cob3l k) default).obj X := fun X =>
    eqToIso (congrArg ((ArcDiagram.radial k).coblOp h).obj (hX X)) ≪≫
      Cob3l.isoMk (ρ _) (ρ' _) (h1 _) (h2 _)
  have hα : ∀ O, (α fun _ => Cob3l.of O).hom = Cob3l.homMk (ρ O) := fun O => Category.id_comp _
  refine (isRelabelled_complexOperation_of_iso hF isSlotAdditive_eval
    (Cob3l.natIsoOfHomMk hF isSlotAdditive_eval α fun P P' C => ?_) (fun X => ?_) fun _ => K).trans
    ((isRelabelled_complexOperation_eval Cob3l.not_isZero K).symm Cob3l.cobIso_inv)
  · obtain ⟨O, rfl⟩ : ∃ O, P = fun _ => O :=
      ⟨P default, funext fun i => congrArg P (Subsingleton.elim i default)⟩
    obtain ⟨O', rfl⟩ : ∃ O', P' = fun _ => O' :=
      ⟨P' default, funext fun i => congrArg P' (Subsingleton.elim i default)⟩
    obtain ⟨C₀, rfl⟩ : ∃ C₀ : Cobordism O O', C = fun _ => C₀ :=
      ⟨C default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
    rw [hα, hα]
    exact (congrArg (· ≫ _) ((ArcDiagram.radial k).coblOp_map h fun _ => C₀)).trans
      ((Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk (hn O O' C₀).symm).trans
        (Cob3l.homMk_comp _ _).symm))
  · obtain ⟨O, rfl⟩ : ∃ O, X = fun _ => Cob3l.of O := ⟨(X default).smoothing, hX X⟩
    exact ⟨⟨Cob3.homMk (ρ O), Cob3.homMk (ρ' O), h1 O, h2 O⟩, (hα O).symm⟩

section Subst

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {n : Fin d → ℕ} {ls : ∀ i, Fin (n i) → ℕ}

/-- The operation of a planar arc diagram with diagrams in its holes is the composite of the
operations, through isomorphisms of `Cob³`. -/
theorem ArcDiagram.exists_sigmaComp_coblOp_iso (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (Fin (n i)) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable) :
    ∃ α : sigmaComp (C := fun x : Σ i, Fin (n i) => Cob3l (ls x.1 x.2)) (Equiv.refl _)
          (fun i => (E i).coblOp (hE i)) (D.coblOp hD) ≅
        slotComp (C := fun x : Σ i, Fin (n i) => Cob3l (ls x.1 x.2)) finSigmaFinEquiv.symm
          (((D.subst E).reindex finSigmaFinEquiv).coblOp h),
      ∀ X, Cob3l.cobIso k (α.hom.app X) := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := D.exists_subst_map_iso E hD hE
  obtain ⟨σ, σ', h1', h2', hn'⟩ := ArcDiagram.exists_reindex_map_iso finSigmaFinEquiv (D.subst E)
    fun P q => (hD.subst hE).smoothing_pair P q
  let e : ∀ O : ∀ x : Σ i, Fin (n i), Smoothing (ls x.1 x.2),
      Cob3.of (D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩) ≅
        Cob3.of (((D.subst E).reindex finSigmaFinEquiv).smoothing
          fun c => O (finSigmaFinEquiv.symm c)) := fun O =>
    ⟨Cob3.homMk (ρ O), Cob3.homMk (ρ' O), h1 O, h2 O⟩ ≪≫
      ⟨Cob3.homMk (σ O), Cob3.homMk (σ' O), h1' O, h2' O⟩
  let lo : LinearOrder (Σ i, Fin (n i)) := sigmaLexOrder fun i => inferInstance
  let A : (∀ x : Σ i, Fin (n i), Cob3l (ls x.1 x.2)) ⥤ Cob3l k :=
    slotComp (C := fun x : Σ i, Fin (n i) => Cob3l (ls x.1 x.2)) finSigmaFinEquiv.symm
      (((D.subst E).reindex finSigmaFinEquiv).coblOp h)
  let B : (∀ x : Σ i, Fin (n i), Cob3l (ls x.1 x.2)) ⥤ Cob3l k :=
    sigmaComp (C := fun x : Σ i, Fin (n i) => Cob3l (ls x.1 x.2)) (Equiv.refl _)
      (fun i => (E i).coblOp (hE i)) (D.coblOp hD)
  have hA : IsSlotAdditive A := isSlotAdditive_slotComp finSigmaFinEquiv.symm
    (((D.subst E).reindex finSigmaFinEquiv).isSlotAdditive_coblOp h)
  have hB : IsSlotAdditive B := isSlotAdditive_sigmaComp (Equiv.refl _)
    (fun i => (E i).isSlotAdditive_coblOp (hE i)) (D.isSlotAdditive_coblOp hD)
  let α : ∀ X, B.obj X ≅ A.obj X := fun X =>
    Cob3l.isoMk (Cob3.cob (e fun x => (X x).smoothing).hom)
      (Cob3.cob (e fun x => (X x).smoothing).inv) (e _).hom_inv_id (e _).inv_hom_id
  refine ⟨Cob3l.natIsoOfHomMk hB hA α fun P P' C => ?_, fun X =>
    ⟨e fun x => (X x).smoothing, rfl⟩⟩
  have hB' : B.map (fun x => Cob3l.homMk (C x)) =
      Cob3l.homMk (D.map fun i => (E i).map fun j => C ⟨i, j⟩) :=
    (congrArg (D.coblOp hD).map (funext fun i => (E i).coblOp_map (hE i) fun j => C ⟨i, j⟩)).trans
      (D.coblOp_map hD _)
  have hA' : A.map (fun x => Cob3l.homMk (C x)) =
      Cob3l.homMk (((D.subst E).reindex finSigmaFinEquiv).map
        fun c => C (finSigmaFinEquiv.symm c)) :=
    ((D.subst E).reindex finSigmaFinEquiv).coblOp_map h _
  rw [hB', hA']
  refine (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk ?_).trans (Cob3l.homMk_comp _ _).symm)
  change Cobordism.comp _ ((ρ P').comp (σ P')) = Cobordism.comp ((ρ P).comp (σ P)) _
  rw [Cobordism.comp_assoc, hn', ← Cobordism.comp_assoc, hn, Cobordism.comp_assoc]
  rfl

/-- **The operations of planar arc diagrams on formal complexes are associative**, up to
relabelling. -/
theorem ArcDiagram.isRelabelled_complexOperation_subst (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (E : ∀ i, ArcDiagram (Fin (n i)) (ls i) (ks i))
    (hE : ∀ i, (E i).IsDrawable) (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (Ω : ∀ i j, Kom (Mat_ (Cob3l (ls i j)))) :
    IsRelabelled (Cob3l.cobIso k)
      (complexOperation (((D.subst E).reindex finSigmaFinEquiv).coblOp h)
        fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
      (complexOperation (D.coblOp hD) fun i => complexOperation ((E i).coblOp (hE i)) (Ω i)) := by
  let lf : ∀ i, LinearOrder (Fin (n i)) := fun i => inferInstance
  let lo : LinearOrder (Σ i, Fin (n i)) := sigmaLexOrder lf
  have hH := ((D.subst E).reindex finSigmaFinEquiv).isSlotAdditive_coblOp h
  have hF := fun i => (E i).isSlotAdditive_coblOp (hE i)
  have hG := D.isSlotAdditive_coblOp hD
  obtain ⟨α, hα⟩ := D.exists_sigmaComp_coblOp_iso hD E hE h
  have s1 := isRelabelled_complexOperation_slotComp (W := fun x : Σ i, Fin (n i) =>
      Cob3l.cobIso (ls x.1 x.2)) finSigmaFinEquiv.symm
    (sigmaLexOrder_symm_lt finSigmaFinEquiv
      (fun i i' j j' hi => finSigmaFinEquiv_lt_of_fst_lt i i' j j' hi)
      fun i j j' hj => finSigmaFinEquiv_lt_of_snd_lt i j j' hj)
    hH (ArcDiagram.cobIso_coblOp_map _ h) (fun _ => Cob3l.cobIso_inv) (fun _ => Cob3l.not_isZero)
    fun x => Ω x.1 x.2
  have s2 := isRelabelled_complexOperation_of_iso
    (isSlotAdditive_sigmaComp (Equiv.refl (Σ i, Fin (n i))) hF hG)
    (isSlotAdditive_slotComp finSigmaFinEquiv.symm hH) α hα fun x => Ω x.1 x.2
  have s3 := isRelabelled_complexOperation_sigmaComp (W := fun i => Cob3l.cobIso (ks i))
    (Equiv.refl (Σ i, Fin (n i)))
    (sigmaLexOrder_lt_of_lt lf) (fun i j j' => (sigmaLexOrder_lt_iff lf i j j').2) hF hG
    (D.cobIso_coblOp_map hD)
    (fun _ => Cob3l.not_isZero) fun x => Ω x.1 x.2
  exact (s1.symm Cob3l.cobIso_inv).trans ((s2.symm Cob3l.cobIso_inv).trans s3)

end Subst

section Algebra

/-- Formal complexes of cobordisms up to the order of their summands and isomorphisms of `Cob³`
between these. -/
def relabelledSetoid (k : ℕ) : Setoid (Kom (Mat_ (Cob3l k))) where
  r := IsRelabelled (Cob3l.cobIso k)
  iseqv := ⟨.refl, fun h => h.symm Cob3l.cobIso_inv, .trans⟩

/-- The operations of the planar wiring diagrams on formal complexes up to relabelling. -/
noncomputable def relabelledWiringAlgebra :
    WiringAlgebra fun k => Quotient (relabelledSetoid k) where
  op D hD x := Quotient.mk _ (complexOperation (D.coblOp hD) fun i => (x i).out)
  op_radial k h x := (Quotient.sound
    (ArcDiagram.isRelabelled_complexOperation_radial k h x.out)).trans x.out_eq
  op_subst D hD _ _ E hE h x := Quotient.sound
    ((D.isRelabelled_complexOperation_subst hD E hE h fun i j => (x i j).out).trans
      (IsRelabelled.complexOperation (D.isSlotAdditive_coblOp hD) (D.cobIso_coblOp_map hD)
        (fun _ => Cob3l.not_isZero) fun _ =>
          (Quotient.mk_out (s := relabelledSetoid _) _).symm Cob3l.cobIso_inv))

/-- **The formal complexes of cobordisms form a planar algebra up to relabelling**: for the
operations of the planar arc diagrams on complexes, the laws of a planar algebra hold up to the
order of the summands and isomorphisms of `Cob³` between these. -/
theorem exists_planarAlgebra_relabelled :
    ∃ A : PlanarAlgebraB fun k => Quotient (relabelledSetoid k),
      ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (Ω : ∀ i, Kom (Mat_ (Cob3l (ks i)))),
        A.op D (fun i => Quotient.mk _ (Ω i)) = Quotient.mk _ (D.complexOp Ω) :=
  ⟨relabelledWiringAlgebra.toPlanarAlgebraB, fun D _ => Quotient.sound
    (IsRelabelled.complexOperation (D.toArcDiagram.isSlotAdditive_coblOp D.planar)
      (D.toArcDiagram.cobIso_coblOp_map D.planar) (fun _ => Cob3l.not_isZero) fun _ =>
        Quotient.mk_out (s := relabelledSetoid _) _)⟩

end Algebra

end BarNatan
