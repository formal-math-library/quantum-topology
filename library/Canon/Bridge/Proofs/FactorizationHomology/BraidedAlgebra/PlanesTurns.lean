/-
The values of the data on planes at rotations and at conjugations by rotations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.WholeUnitLaws
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks

/-!
# Rotations of planes are twists

Coherent data on families of planes send a loop at an identity to an automorphism of every family
of objects, and a conjugate of a morphism by two such loops to the two automorphisms.  For the data
of coherent comparisons on half planes, planes turned once round counterclockwise act by the
twists.

* `PlanesPseudo.Acts`: a loop at an identity acts by given automorphisms.
* `PlanesPseudo.map_conj`: conjugating a morphism by two loops.
* `HalfPlane.ValComparison.acts_turn`: full turns act by the twists.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam Disk2Op

universe w

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k}

/-- An endomorphism read through a comparison with a right inverse. -/
theorem eq_of_comparison {C : Type*} [Category C] {a b : C} {P : a ⟶ a} {c : a ⟶ b} {M : b ⟶ b}
    {u : b ⟶ a} {t : a ⟶ a} (h : P ≫ c = c ≫ M) (hu : c ≫ u = 𝟙 a) (hm : M ≫ u = u ≫ t) :
    P = t := by
  calc P = P ≫ c ≫ u := by rw [hu, Category.comp_id]
    _ = c ≫ M ≫ u := by rw [← Category.assoc, h, Category.assoc]
    _ = t := by rw [hm, ← Category.assoc, hu, Category.id_comp]

namespace PlanesPseudo

variable (V : PlanesPseudo A) {l m n : ℕ}

/-- The loop `γ` at the identity of a family of planes acts by `τ`. -/
def Acts (γ : Path (𝟙 (planes.{w + 1} n)) (𝟙 _))
    (τ : ∀ x : (planesPower A n).total, x ⟶ x) : Prop :=
  ∀ x, cellApp ((V.val n n).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩) (Path.Homotopic.Quotient.mk γ)) x ≫
    cellApp (V.unit n) x = cellApp (V.unit n) x ≫ τ x

variable {V}

/-- A loop followed by a morphism. -/
theorem map_postcomp {γ : Path (𝟙 (planes.{w + 1} m)) (𝟙 _)}
    {τ : ∀ x : (planesPower A m).total, x ⟶ x} (hγ : V.Acts γ τ)
    (g : planes.{w + 1} m ⟶ planes.{w + 1} n) (P : Path g g) (hP : ∀ t, P t = γ t ≫ g)
    (x : (planesPower A m).total) :
    cellApp ((V.val m n).map (X := ⟨g⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk P)) x =
      (PrOp.Fam.Hom.functor ((V.val m n).obj ⟨g⟩)).map (τ x) := by
  have hPe : P =
      pathPostcomp continuousComp_surfaceFam γ g (Category.id_comp g) (Category.id_comp g) :=
    Path.ext (funext hP)
  rw [hPe]
  exact eq_of_comparison (V.comp_left γ g (Category.id_comp g) (Category.id_comp g) x)
    (V.unit_comp g x) (((PrOp.Fam.Hom.functor ((V.val m n).obj ⟨g⟩)).map_comp _ _).symm.trans
      ((congrArg _ (hγ x)).trans ((PrOp.Fam.Hom.functor ((V.val m n).obj ⟨g⟩)).map_comp _ _)))

/-- A morphism followed by a loop. -/
theorem map_precomp {δ : Path (𝟙 (planes.{w + 1} n)) (𝟙 _)}
    {τ : ∀ x : (planesPower A n).total, x ⟶ x} (hδ : V.Acts δ τ)
    (f : planes.{w + 1} m ⟶ planes.{w + 1} n) (P : Path f f) (hP : ∀ t, P t = f ≫ δ t)
    (x : (planesPower A m).total) :
    cellApp ((V.val m n).map (X := ⟨f⟩) (Y := ⟨f⟩) (Path.Homotopic.Quotient.mk P)) x =
      τ ((PrOp.Fam.Hom.functor ((V.val m n).obj ⟨f⟩)).obj x) := by
  have hPe : P =
      pathPrecomp continuousComp_surfaceFam f δ (Category.comp_id f) (Category.comp_id f) :=
    Path.ext (funext hP)
  rw [hPe]
  exact eq_of_comparison (V.comp_right f δ (Category.comp_id f) (Category.comp_id f) x)
    (V.comp_unit f x) (hδ _)

/-- Conjugating a morphism by two loops. -/
theorem map_conj {γ : Path (𝟙 (planes.{w + 1} m)) (𝟙 _)}
    {τ : ∀ x : (planesPower A m).total, x ⟶ x} (hγ : V.Acts γ τ)
    {δ : Path (𝟙 (planes.{w + 1} n)) (𝟙 _)} {υ : ∀ x : (planesPower A n).total, x ⟶ x}
    (hδ : V.Acts δ υ) (f : planes.{w + 1} m ⟶ planes.{w + 1} n) (P : Path f f)
    (hP : ∀ t, P t = γ t ≫ f ≫ δ t) (x : (planesPower A m).total) :
    cellApp ((V.val m n).map (X := ⟨f⟩) (Y := ⟨f⟩) (Path.Homotopic.Quotient.mk P)) x =
      (PrOp.Fam.Hom.functor ((V.val m n).obj ⟨f⟩)).map (τ x) ≫
        υ ((PrOp.Fam.Hom.functor ((V.val m n).obj ⟨f⟩)).obj x) := by
  have hC := continuousComp_surfaceFam.{w}
  let F : C((planes.{w + 1} m ⟶ planes.{w + 1} m) × (planes.{w + 1} n ⟶ planes.{w + 1} n),
      planes.{w + 1} m ⟶ planes.{w + 1} n) :=
    ⟨fun q => q.1 ≫ f ≫ q.2, (hC _ _ _).comp (continuous_fst.prodMk ((hC _ _ _).comp
      (continuous_const.prodMk continuous_snd)))⟩
  let P₁ : Path f f := pathPostcomp hC γ f (Category.id_comp f) (Category.id_comp f)
  let P₂ : Path f f := pathPrecomp hC f δ (Category.comp_id f) (Category.comp_id f)
  have hh : Path.Homotopic P (P₁.trans P₂) := by
    have hF : f = F (𝟙 _, 𝟙 _) := by simp [F]
    let H₁ := Path.Homotopy.transRefl γ
    let H₂ := Path.Homotopy.reflTrans δ
    have hp : Path.Homotopic ((γ.trans (Path.refl _)).prod ((Path.refl _).trans δ)) (γ.prod δ) :=
      ⟨{ toFun := fun q => (H₁ q, H₂ q)
         continuous_toFun := H₁.continuous.prodMk H₂.continuous
         map_zero_left := fun t => Prod.ext (H₁.apply_zero t) (H₂.apply_zero t)
         map_one_left := fun t => Prod.ext (H₁.apply_one t) (H₂.apply_one t)
         prop' := fun t x hx => Prod.ext (H₁.eq_fst t hx) (H₂.eq_fst t hx) }⟩
    have hm := hp.map F
    rw [← Path.trans_prod_eq_prod_trans, Path.map_trans] at hm
    have e : P = ((γ.prod δ).map F.continuous).cast hF hF := Path.ext (funext fun t => hP t)
    have e' : P₁.trans P₂ = (((γ.prod (Path.refl _)).map F.continuous).trans
        (((Path.refl _).prod δ).map F.continuous)).cast hF hF := Path.ext (funext fun t => by
      rw [Path.cast_coe, Path.trans_apply, Path.trans_apply]
      split_ifs <;> simp [P₁, P₂, F, pathPostcomp_apply] <;> rfl)
    rw [e, e']
    obtain ⟨H⟩ := hm
    exact ⟨(H.symm.pathCast hF hF)⟩
  have hmap : Path.Homotopic.Quotient.mk P = (Path.Homotopic.Quotient.mk P₁).trans
      (Path.Homotopic.Quotient.mk P₂) :=
    (Path.Homotopic.Quotient.eq.2 hh).trans (Path.Homotopic.Quotient.mk_trans P₁ P₂)
  refine (congrArg (fun q => cellApp ((V.val m n).map (X := ⟨f⟩) (Y := ⟨f⟩) q) x) hmap).trans
    ((congrArg (fun q => cellApp q x) ((V.val m n).map_comp (X := ⟨f⟩) (Y := ⟨f⟩) (Z := ⟨f⟩)
      _ _)).trans ((cellApp_comp _ _ x).trans (congrArg₂ (· ≫ ·) ?_ ?_)))
  · exact map_postcomp hγ f P₁ (fun _ => rfl) x
  · exact map_precomp hδ f P₂ (fun _ => rfl) x

/-- A loop run backwards acts by the inverses. -/
theorem Acts.symm {γ : Path (𝟙 (planes.{w + 1} n)) (𝟙 _)}
    {τ : ∀ x : (planesPower A n).total, x ≅ x} (hγ : V.Acts γ fun x => (τ x).hom) :
    V.Acts γ.symm fun x => (τ x).inv := by
  intro x
  set a := cellApp ((V.val n n).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩) (Path.Homotopic.Quotient.mk γ)) x
  set b := cellApp ((V.val n n).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩)
    (Path.Homotopic.Quotient.mk γ.symm)) x
  have hba : b ≫ a = 𝟙 _ := by
    refine ((cellApp_comp _ _ x).symm.trans (congrArg (fun q => cellApp q x)
      ((V.val n n).map_comp _ _).symm)).trans ?_
    refine (congrArg (fun q => cellApp ((V.val n n).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩) q) x)
      ?_).trans ((congrArg (fun q => cellApp q x) ((V.val n n).map_id ⟨𝟙 _⟩)).trans
        (cellApp_id _ x))
    exact (Path.Homotopic.Quotient.mk_trans _ _).symm.trans
      (Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩)
  have h : a ≫ cellApp (V.unit n) x = cellApp (V.unit n) x ≫ (τ x).hom := hγ x
  exact (Iso.eq_comp_inv (τ x)).2 ((Category.assoc _ _ _).trans
    ((congrArg (b ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cellApp (V.unit n) x) hba).trans (Category.id_comp _)))))

end PlanesPseudo

namespace HalfPlane

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

/-- A plane kept is a renumbering. -/
theorem planesMor_planeProj {n : ℕ} (j : Fin n) :
    ∃ h, planesMor (planeProj.{w + 1} j) =
      Mor.inert (fun i => if i = j then some (0 : Fin 1) else none) h := by
  have h : Mor.IsInert fun i : Fin n => if i = j then some (0 : Fin 1) else none :=
    fun a => ⟨j, by simp [Subsingleton.elim a 0], fun i hi => by
      by_contra hne
      simp [hne] at hi⟩
  refine ⟨h, Mor.ext (funext fun i => ?_) fun i a h₁ h₂ z => ?_⟩
  · show OperadicNerve.Fam.Hom.index (planeProj.{w + 1} j) i = if i = j then some 0 else none
    change Sum.elim (fun _ => none) (fun p => some p.1) (pickComponent.{w + 1} _ i) = _
    by_cases hi : i = j
    · subst hi
      rw [if_pos rfl, pickComponent_apply (σ := fun _ : Fin 1 => i)
        (Function.injective_of_subsingleton _) 0]
      rfl
    · rw [if_neg hi, pickComponent_eq_inl fun _ => Ne.symm hi]
      rfl
  · have hi : i = j := by
      by_contra hne
      simp [Mor.index_inert, hne] at h₂
    subst hi
    have hm : planeMemberMap (planeProj.{w + 1} i) i = id := by
      show Sum.elim (fun _ => id) (fun p => planeComplexMap p.2) (pickComponent.{w + 1} _ i) = id
      rw [pickComponent_apply (σ := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _) 0]
      exact planeComplexMap_id.{w + 1}
    refine Eq.trans ?_ (Mor.disc_inert _ h h₂ z).symm
    rw [disc_planesMor, hm, id_eq, spreadDisc.symm_apply_apply]

/-- The twists of a family of objects. -/
def twists {n : ℕ} (x : (planesPower A n).total) : x ≅ x where
  hom j := (BalancedBraided.twist (x j)).hom
  inv j := (BalancedBraided.twist (x j)).inv
  hom_inv_id := funext fun j => (BalancedBraided.twist (x j)).hom_inv_id
  inv_hom_id := funext fun j => (BalancedBraided.twist (x j)).inv_hom_id

/-- A loop through the configurations of the full turn is the twist. -/
theorem twist_top_of_eq (a : Mor 1 1) (ha : a = Mor.id 1) (P : Path a a)
    (hP : ∀ t, P t = Mor.ofConfig ((DiscMotion.fullTurn 0).config t))
    (x : (planesPower A 1).total) :
    ((Val σ 1 1).map (X := ⟨a⟩) (Y := ⟨a⟩) (Path.Homotopic.Quotient.mk P)).app x ≫
        cellApp (unitCell σ ψ a ha) x = cellApp (unitCell σ ψ a ha) x ≫ (twists x).hom := by
  subst ha
  rw [cellApp_unitCell]
  funext i
  obtain rfl := Subsingleton.elim i 0
  exact twist_top (σ := σ) (ψ := ψ) P hP (x : Fin 1 → A.carrier)

/-- A whole turn is the identity. -/
theorem turn_full {m : ℕ} {θ : ℝ} (h : Complex.exp (θ * Complex.I) = 1) :
    (turn m θ).toHom.{w + 1} = 𝟙 _ := by
  rw [← PlanesEmbedding.toHom_refl]
  refine congrArg PlanesEmbedding.toHom (eq_of_complexMap rfl fun i z => ?_)
  rw [complexMap_turn, h, one_mul]
  simp [complexMap, PlanesEmbedding.refl]

theorem rotationIsotopy_zero : (rotationIsotopy 0).toHom.{w + 1} = 𝟙 _ :=
  turn_full (by simp)

theorem rotationIsotopy_one : (rotationIsotopy 1).toHom.{w + 1} = 𝟙 _ :=
  turn_full (by simp [Complex.exp_two_pi_mul_I])

/-- Turning planes and keeping one is keeping it and turning it. -/
theorem turn_comp_planeProj {n : ℕ} (j : Fin n) (θ : ℝ) :
    (turn n θ).toHom.{w + 1} ≫ planeProj j = planeProj j ≫ (turn 1 θ).toHom :=
  toHom_comp_planeProj_eq_pick _ _ (Function.injective_of_subsingleton _) (fun _ => rfl)
    (fun _ h e => h 0 e.symm) fun _ => rfl

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- One plane turned once round acts by the twist. -/
theorem acts_rotation (γ : Path (𝟙 (planes.{w + 1} 1)) (𝟙 _))
    (hγ : ∀ t, γ t = (rotationIsotopy t).toHom) :
    V.planesPseudo.Acts γ fun x => (twists x).hom :=
  fun x => twist_top_of_eq (planesMor (𝟙 (planes.{w + 1} 1))) (planesMor_id 1)
    (γ.map planesMor.continuous) (fun t => by
      show planesMor (γ t) = _
      rw [hγ, ← spreadConfig_fullTurn, planesMor_spreadConfig]) x

/-- Planes turned once round act by the twists. -/
theorem acts_turn {n : ℕ} (γ : Path (𝟙 (planes.{w + 1} n)) (𝟙 _))
    (hγ : ∀ t, γ t = (turn n (2 * Real.pi * t)).toHom) :
    V.planesPseudo.Acts γ fun x => (twists x).hom := by
  intro x
  let u := V.planesPseudo.unit n
  let m := cellApp ((V.planesPseudo.val n n).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩)
    (Path.Homotopic.Quotient.mk γ))
  let τ : ∀ y : (planesPower A n).total, y ⟶ y := fun y => u.1.inv.app y ≫ m y ≫ cellApp u y
  have hτ : V.planesPseudo.Acts γ τ := fun y =>
    (u.1.hom_inv_id_app_assoc y (m y ≫ cellApp u y)).symm
  have key : ∀ j, τ x j = (BalancedBraided.twist (x j)).hom := by
    intro j
    let rot : Path (𝟙 (planes.{w + 1} 1)) (𝟙 _) :=
      (tamePath isTame_rotationIsotopy).cast rotationIsotopy_zero.symm rotationIsotopy_one.symm
    let P : Path (planeProj.{w + 1} j) (planeProj j) := pathPostcomp continuousComp_surfaceFam γ
      (planeProj j) (Category.id_comp _) (Category.id_comp _)
    have h₁ := PlanesPseudo.map_postcomp hτ (planeProj j) P (fun _ => rfl) x
    have h₂ := PlanesPseudo.map_precomp (V.acts_rotation rot fun _ => rfl) (planeProj j) P
      (fun t => (congrArg (· ≫ _) (hγ t)).trans (turn_comp_planeProj j _)) x
    obtain ⟨hq, he⟩ := planesMor_planeProj (n := n) j
    let a : (Val σ n 1).obj ⟨planesMor (planeProj.{w + 1} j)⟩ ≅ inertLabel _ hq :=
      eqToIso (congrArg (fun f => (Val σ n 1).obj ⟨f⟩) he) ≪≫ inertAt σ ψ _ hq
    have hn := congrFun (a.hom.naturality (τ x)) 0
    have hs : source _ hq (0 : Fin 1) = j := ((hq 0).choose_spec.2 j (if_pos rfl)).symm
    have h₀ := congrFun (h₁.symm.trans h₂) 0
    have hk : τ x (source _ hq 0) = (BalancedBraided.twist (x (source _ hq 0))).hom := by
      have : IsIso (a.hom.app x 0) :=
        ⟨a.inv.app x 0, congrFun (a.hom_inv_id_app x) 0, congrFun (a.inv_hom_id_app x) 0⟩
      refine (cancel_epi (a.hom.app x 0)).1 ?_
      refine hn.symm.trans ((congrArg (· ≫ a.hom.app x 0) h₀).trans ?_)
      exact (BalancedBraided.twist_naturality (a.hom.app x 0)).symm
    rwa [hs] at hk
  exact (hτ x).trans (congrArg (_ ≫ ·) (funext key))

end ValComparison

end HalfPlane

end FactorizationHomology.Bridge

end
