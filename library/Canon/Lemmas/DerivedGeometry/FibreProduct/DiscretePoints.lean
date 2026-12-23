import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.Lemmas.DerivedGeometry.FibreProduct.VerticalTriangles
import Canon.Lemmas.DerivedGeometry.SpecDiscretePoints
import Canon.Lemmas.InfinityCat.SquarePointUniversal
import Canon.Lemmas.InfinityCat.SquarePointEdges

/-!
# Points over ordinary algebras of fibre products of affine prestacks

Let two maps of prestacks `φ ψ : Z ⟶ Z'`, whose points have strongly initial ones over the
discrete algebras `R` and `R'`, induce `f g : R' ⟶ R`, and let `D` be the pushout of `f` and `g`.
Over ordinary algebras the points of the fibre product of `φ` and `ψ` are the pairs of maps out of
`R` that agree on `R'`, with no loops: they are those of `D`.

## Main results

* `DerivedGeometry.Prestack.exists_discretePoint_fibreProduct`: points from pairs of maps.
* `DerivedGeometry.Prestack.exists_edge_vertical_fibreProduct`: points with the same maps.
* `DerivedGeometry.Prestack.exists_isStronglyInitial_fibreProduct_discrete`: the point over `D`.
* `DerivedGeometry.Prestack.exists_trivialFibration_fibreProduct_discrete`: the points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits MonoidalCategory
open CartesianMonoidalCategory
open SSet.ArrowVertex (pullbackSimplex fst_pullbackSimplex snd_pullbackSimplex)

noncomputable section

namespace DerivedGeometry.Prestack

open SupportConditions DiscretePoint

variable {k : Type u} [Field k] [CharZero k] {Z Z' : Prestack k} {φ ψ : Z ⟶ Z'}

/-- The first projection of a point of the fibre product over an ordinary algebra. -/
abbrev fstPoint (p : DiscretePoint (fibreProduct φ ψ).proj) : DiscretePoint Z.proj :=
  p.map (Hom.points (fibreProduct.fst φ ψ)) (Hom.points_proj _)

/-- The second projection of a point of the fibre product over an ordinary algebra. -/
abbrev sndPoint (p : DiscretePoint (fibreProduct φ ψ).proj) : DiscretePoint Z.proj :=
  p.map (Hom.points (fibreProduct.snd φ ψ)) (Hom.points_proj _)

/-- The path of a point over an ordinary algebra is vertical. -/
theorem isOverArrow_vertexPath (p : DiscretePoint (fibreProduct φ ψ).proj) :
    IsOverArrow (discretePoints k) Z'.proj (𝟙 (ULiftHom.objUp p.R))
      (pathFibreProduct.vertexPath φ.hom ψ.hom p.pt) := by
  have h : Z'.proj.app _ (pathFibreProduct.vertexPath φ.hom ψ.hom p.pt).edge =
      (animatedAlgebras k).σ 0 ((fibreProduct φ ψ).proj.app _ p.pt) :=
    (congrArg (fun m : (pathFibreProduct φ.hom ψ.hom).left ⊗ Δ[1] ⟶ animatedAlgebras k =>
      m.app (op ⦋1⦌) ((pathFibreProduct φ.hom ψ.hom).left.σ 0 p.pt, SSet.yonedaEquiv (𝟙 Δ[1])))
      (pathFibreProduct.homotopy_hom φ.hom ψ.hom)).trans
        (σ_naturality_apply (fibreProduct φ ψ).proj 0 p.pt)
  refine (isOverArrow_id_iff_discreteEdge _).2 (h.trans ?_)
  exact (congrArg ((animatedAlgebras k).σ 0) p.over).trans
    ((σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 _).symm.trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌))
        ((congrArg ((nerve (CommAlgCat.{u} k)).σ 0) (ComposableArrows.ext₀ rfl)).trans
          (nerve.σ₀_mk₀_eq p.R))))

variable {R R' : CommAlgCat.{u} k} (f g : R' ⟶ R) {z : Z.points _⦋0⦌} {v : Z'.points _⦋0⦌}
  (hzR : Z.proj.app _ z = discreteVertex R) (hvR : Z'.proj.app _ v = discreteVertex R')
  (hz : IsStronglyInitial z) (hv : IsStronglyInitial v)
  (af : Edge v ((Hom.points φ).app _ z)) (haf : Z'.proj.app _ af.edge = (discreteEdge f).edge)
  (ag : Edge v ((Hom.points ψ).app _ z)) (hag : Z'.proj.app _ ag.edge = (discreteEdge g).edge)

include hvR af haf ag hag in
/-- **Points from pairs of maps that agree.** -/
theorem exists_discretePoint_fibreProduct {T : CommAlgCat.{u} k} (x y : R ⟶ T)
    (h : f ≫ x = g ≫ y) :
    ∃ (p : (fibreProduct φ ψ).points _⦋0⦌) (hp : (fibreProduct φ ψ).proj.app _ p = discreteVertex T)
      (a : Edge z (fstPoint ⟨p, T, hp⟩).pt) (b : Edge z (sndPoint ⟨p, T, hp⟩).pt),
      hom (x := ⟨z, R, hzR⟩) (y := fstPoint ⟨p, T, hp⟩) a = x ∧
      hom (x := ⟨z, R, hzR⟩) (y := sndPoint ⟨p, T, hp⟩) b = y := by
  let zP : DiscretePoint Z.proj := ⟨z, R, hzR⟩
  let vP : DiscretePoint Z'.proj := ⟨v, R', hvR⟩
  obtain ⟨zx, hzx, ex, -, hx⟩ := exists_lift Z.property zP x
  obtain ⟨zy, hzy, ey, -, hy⟩ := exists_lift Z.property zP y
  let mx : DiscretePoint Z'.proj :=
    (⟨zx, T, hzx⟩ : DiscretePoint Z.proj).map (Hom.points φ) (Hom.points_proj φ)
  let my : DiscretePoint Z'.proj :=
    (⟨zy, T, hzy⟩ : DiscretePoint Z.proj).map (Hom.points ψ) (Hom.points_proj ψ)
  obtain ⟨c₁, hc₁⟩ := exists_comp Z'.property (x := vP)
    (y := zP.map (Hom.points φ) (Hom.points_proj φ)) (z := mx) af (ex.map (Hom.points φ))
  obtain ⟨c₂, hc₂⟩ := exists_comp Z'.property (x := vP)
    (y := zP.map (Hom.points ψ) (Hom.points_proj ψ)) (z := my) ag (ey.map (Hom.points ψ))
  obtain ⟨path, hpath, -⟩ := exists_factor Z'.property (x := vP) (y := mx) (z := my) c₁ c₂
    (φ := 𝟙 T) (by
      rw [hc₁, hc₂, hom_map (y := ⟨zx, T, hzx⟩) ex _ (Hom.points_proj φ),
        hom_map (y := ⟨zy, T, hzy⟩) ey _ (Hom.points_proj ψ), hx, hy]
      refine (congrArg (fun m => (m ≫ x) ≫ 𝟙 T) (hom_eq_of_edge haf)).trans
        ((Category.comp_id _).trans (h.trans ?_))
      exact (congrArg (· ≫ y) (hom_eq_of_edge hag)).symm)
  have hT : discreteVertex T =
      (discretePoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULiftHom.objUp T)) :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨p, hp, hpx, hpy, -⟩ := pathFibreProduct.exists_vertex_of_path (f := φ.hom) (g := ψ.hom)
    (Θ := discretePoints k) (R := ULiftHom.objUp T) (x := zx) (w := zy) (hzx.trans hT)
    (hzy.trans hT) path ((isOverArrow_id_iff_discreteEdge path).2 hpath)
  subst hpx hpy
  exact ⟨p, hp.trans hT.symm, ex, ey, hx, hy⟩

include hv in
/-- **Points with the same maps are joined by vertical edges.** -/
theorem exists_edge_vertical_fibreProduct {T : CommAlgCat.{u} k}
    {p p' : (fibreProduct φ ψ).points _⦋0⦌}
    (hp : (fibreProduct φ ψ).proj.app _ p = discreteVertex T)
    (hp' : (fibreProduct φ ψ).proj.app _ p' = discreteVertex T)
    (a : Edge z (fstPoint ⟨p, T, hp⟩).pt) (b : Edge z (sndPoint ⟨p, T, hp⟩).pt)
    (a' : Edge z (fstPoint ⟨p', T, hp'⟩).pt) (b' : Edge z (sndPoint ⟨p', T, hp'⟩).pt)
    (ha : hom (x := ⟨z, R, hzR⟩) (y := fstPoint ⟨p, T, hp⟩) a =
      hom (x := ⟨z, R, hzR⟩) (y := fstPoint ⟨p', T, hp'⟩) a')
    (hb : hom (x := ⟨z, R, hzR⟩) (y := sndPoint ⟨p, T, hp⟩) b =
      hom (x := ⟨z, R, hzR⟩) (y := sndPoint ⟨p', T, hp'⟩) b') :
    ∃ e : Edge p p', (fibreProduct φ ψ).proj.app _ e.edge = (discreteEdge (𝟙 T)).edge := by
  obtain ⟨ξ, hξ, -⟩ := exists_factor Z.property (x := ⟨z, R, hzR⟩)
    (y := fstPoint ⟨p, T, hp⟩) (z := fstPoint ⟨p', T, hp'⟩) (φ := 𝟙 T) a a'
    ((Category.comp_id (hom (x := ⟨z, R, hzR⟩) (y := fstPoint ⟨p, T, hp⟩) a)).trans ha)
  obtain ⟨η, hη, -⟩ := exists_factor Z.property (x := ⟨z, R, hzR⟩)
    (y := sndPoint ⟨p, T, hp⟩) (z := sndPoint ⟨p', T, hp'⟩) (φ := 𝟙 T) b b'
    ((Category.comp_id (hom (x := ⟨z, R, hzR⟩) (y := sndPoint ⟨p, T, hp⟩) b)).trans hb)
  have hξ' : IsOverArrow (discretePoints k) Z'.proj (𝟙 (ULiftHom.objUp T))
      (ξ.map (Hom.points φ)) := (isOverArrow_id_iff_discreteEdge _).2
    ((congrArg (fun m : Z.points ⟶ animatedAlgebras k => m.app _ ξ.edge)
      (Hom.points_proj φ)).trans hξ)
  have hη' : IsOverArrow (discretePoints k) Z'.proj (𝟙 (ULiftHom.objUp T))
      (η.map (Hom.points ψ)) := (isOverArrow_id_iff_discreteEdge _).2
    ((congrArg (fun m : Z.points ⟶ animatedAlgebras k => m.app _ η.edge)
      (Hom.points_proj ψ)).trans hη)
  have hpath := isOverArrow_vertexPath (φ := φ) (ψ := ψ) ⟨p, T, hp⟩
  obtain ⟨d, hd⟩ := SSet.leftFibrations.exists_overComposite_comp Z'.property hpath hη'
  obtain ⟨e, he, -⟩ := pathFibreProduct.exists_edge_of_square φ.hom ψ.hom (discretePoints k)
    (ρ := 𝟙 (ULiftHom.objUp T)) ξ η ((isOverArrow_id_iff_discreteEdge _).2 hξ)
    ((isOverArrow_id_iff_discreteEdge _).2 hη) (d := d)
    (isOverComposite_of_vertical Z'.property hv _ _ d hξ' (isOverArrow_vertexPath ⟨p', T, hp'⟩)
      (by simpa using hd.long)) hd
  exact ⟨e, (isOverArrow_id_iff_discreteEdge e).1 he⟩

include hz hv hvR af haf ag hag in
/-- **The point over the pushout**, strongly initial among the points over ordinary algebras. -/
theorem exists_isStronglyInitial_fibreProduct_discrete {D : CommAlgCat.{u} k} {i j : R ⟶ D}
    (hD : IsPushout f g i j) {w : (fibreProduct φ ψ).points _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ (p : (fibreProduct φ ψ).points _⦋0⦌) (hp : (fibreProduct φ ψ).proj.app _ p = discreteVertex D)
      (a : Edge z (fstPoint ⟨p, D, hp⟩).pt) (b : Edge z (sndPoint ⟨p, D, hp⟩).pt),
      hom (x := ⟨z, R, hzR⟩) (y := fstPoint ⟨p, D, hp⟩) a = i ∧
      hom (x := ⟨z, R, hzR⟩) (y := sndPoint ⟨p, D, hp⟩) b = j ∧
      IsStronglyInitial (X := (Limits.pullback (fibreProduct φ ψ).proj
          (animatedAlgebras.ofAlgebraFunctor k) : SSet.{u + 1}))
        (pullbackSimplex p (nerveEquiv.symm D) hp) := by
  obtain ⟨hA, hN, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  let W := fibreProduct φ ψ
  let G := animatedAlgebras.ofAlgebraFunctor k
  have := quasicategory_of_leftFibrations Z.property
  have := quasicategory_of_leftFibrations Z'.property
  have := quasicategory_of_leftFibrations W.property
  have hsnd : leftFibrations (Limits.pullback.snd W.proj G) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ W.property
  have : Quasicategory (Limits.pullback W.proj G : SSet.{u + 1}) := by
    have := hsnd.innerFibration
    exact quasicategory_of_innerFibration (Limits.pullback.snd W.proj G)
  obtain ⟨v₀, hv₀, -⟩ := adj.exists_isStronglyInitial_pullback W.proj W.property hw
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : CommAlgCat.{u} k,
      (Limits.pullback.snd W.proj G).app _ v₀ = nerveEquiv.symm D₀ :=
    ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  obtain ⟨p₀, hp₀, rfl⟩ : ∃ (p₀ : W.points _⦋0⦌) (hp₀ : W.proj.app _ p₀ = discreteVertex D₀),
      v₀ = pullbackSimplex p₀ (nerveEquiv.symm D₀) hp₀ := by
    have hp₀ : W.proj.app _ ((Limits.pullback.fst W.proj G).app _ v₀) = discreteVertex D₀ :=
      (app_fst_pullback W.proj G v₀).trans (congrArg (G.app _) hD₀)
    refine ⟨_, hp₀, pullbackSimplex_ext ?_ ?_⟩
    · exact (fst_pullbackSimplex (f := W.proj) (g := G) _ _ hp₀).symm
    · exact hD₀.trans (snd_pullbackSimplex (f := W.proj) (g := G) _ _ hp₀).symm
  let zP : DiscretePoint Z.proj := ⟨z, R, hzR⟩
  let vP : DiscretePoint Z'.proj := ⟨v, R', hvR⟩
  let P₀ : DiscretePoint W.proj := ⟨p₀, D₀, hp₀⟩
  obtain ⟨a₀⟩ := hz.nonempty_edge (fstPoint P₀).pt
  obtain ⟨b₀⟩ := hz.nonempty_edge (sndPoint P₀).pt
  let q₁ : R ⟶ D₀ := hom (x := zP) (y := fstPoint P₀) a₀
  let q₂ : R ⟶ D₀ := hom (x := zP) (y := sndPoint P₀) b₀
  -- the maps of the universal point agree, by its path
  have hq : f ≫ q₁ = g ≫ q₂ := by
    let m₁ := (fstPoint P₀).map (Hom.points φ) (Hom.points_proj φ)
    let m₂ := (sndPoint P₀).map (Hom.points ψ) (Hom.points_proj ψ)
    let path : Edge m₁.pt m₂.pt := pathFibreProduct.vertexPath φ.hom ψ.hom p₀
    obtain ⟨c₁, hc₁⟩ := exists_comp Z'.property (x := vP)
      (y := zP.map (Hom.points φ) (Hom.points_proj φ)) (z := m₁) af (a₀.map (Hom.points φ))
    obtain ⟨c₂, hc₂⟩ := exists_comp Z'.property (x := vP)
      (y := zP.map (Hom.points ψ) (Hom.points_proj ψ)) (z := m₂) ag (b₀.map (Hom.points ψ))
    obtain ⟨c, hc⟩ := exists_comp Z'.property (x := vP) (y := m₁) (z := m₂) c₁ path
    have hid : hom (x := m₁) (y := m₂) path = 𝟙 D₀ :=
      hom_eq_of_edge ((isOverArrow_id_iff_discreteEdge _).1 (isOverArrow_vertexPath P₀))
    have h := hom_eq_of_isStronglyInitial (x := vP) (y := m₂) hv c c₂
    rw [hc, hc₁, hc₂, hid, hom_map (x := zP) (y := fstPoint P₀) a₀ _ (Hom.points_proj φ),
      hom_map (x := zP) (y := sndPoint P₀) b₀ _ (Hom.points_proj ψ)] at h
    refine (congrArg (· ≫ q₁) (hom_eq_of_edge haf)).symm.trans
      ((Category.comp_id _).symm.trans (h.trans ?_))
    exact congrArg (· ≫ q₂) (hom_eq_of_edge hag)
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ : ∃ Ψ : D ⟶ D₀, i ≫ Ψ = q₁ ∧ j ≫ Ψ = q₂ :=
    ⟨hD.desc q₁ q₂ hq, hD.inl_desc _ _ _, hD.inr_desc _ _ _⟩
  obtain ⟨p, hp, a, b, ha, hb⟩ :=
    exists_discretePoint_fibreProduct f g hzR hvR af haf ag hag i j hD.w
  refine ⟨p, hp, a, b, ha, hb, ?_⟩
  -- the edge out of the universal point
  obtain ⟨e⟩ := hv₀.nonempty_edge (pullbackSimplex p (nerveEquiv.symm D) hp)
  obtain ⟨χ, hχ⟩ : ∃ χ : D₀ ⟶ D,
      (Limits.pullback.snd W.proj G).app _ e.edge = (nerve.edgeMk χ).edge := by
    let e' : Edge (nerveEquiv.symm D₀) (nerveEquiv.symm D) :=
      (e.map (Limits.pullback.snd W.proj G)).ofEq (snd_pullbackSimplex _ _ _) (snd_pullbackSimplex _ _ _)
    exact ⟨nerve.homEquiv e', (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply e')).symm⟩
  let eW : Edge p₀ p := (e.map (Limits.pullback.fst W.proj G)).ofEq (fst_pullbackSimplex _ _ _)
    (fst_pullbackSimplex _ _ _)
  have heW : W.proj.app _ eW.edge = (discreteEdge χ).edge :=
    (app_fst_pullback W.proj G e.edge).trans (congrArg (G.app _) hχ)
  have hχi : ∀ (η : W ⟶ Z) (q : R ⟶ D₀) (i' : R ⟶ D) (e₀ : Edge z ((Hom.points η).app _ p₀))
      (e₁ : Edge z ((Hom.points η).app _ p)),
      hom (x := zP) (y := P₀.map (Hom.points η) (Hom.points_proj η)) e₀ = q →
      hom (x := zP) (y := (⟨p, D, hp⟩ : DiscretePoint W.proj).map (Hom.points η)
        (Hom.points_proj η)) e₁ = i' → q ≫ χ = i' := by
    intro η q i' e₀ e₁ h₀ h₁
    obtain ⟨c, hc⟩ := exists_comp Z.property (x := zP)
      (y := P₀.map (Hom.points η) (Hom.points_proj η))
      (z := (⟨p, D, hp⟩ : DiscretePoint W.proj).map (Hom.points η) (Hom.points_proj η))
      e₀ (eW.map (Hom.points η))
    rw [← h₁, hom_eq_of_isStronglyInitial (x := zP) hz e₁ c, hc, h₀,
      hom_map (x := P₀) (y := ⟨p, D, hp⟩) eW _ (Hom.points_proj η)]
    exact congrArg (q ≫ ·) (hom_eq_of_edge (x := P₀) (y := ⟨p, D, hp⟩) heW).symm
  have hi : q₁ ≫ χ = i := hχi (fibreProduct.fst φ ψ) q₁ i a₀ a rfl ha
  have hj : q₂ ≫ χ = j := hχi (fibreProduct.snd φ ψ) q₂ j b₀ b rfl hb
  have hΨχ : Ψ ≫ χ = 𝟙 D := hD.hom_ext
    (by rw [reassoc_of% hΨ₁, hi, Category.comp_id])
    (by rw [reassoc_of% hΨ₂, hj, Category.comp_id])
  -- moved back along `Ψ`, it has the maps of the universal point
  obtain ⟨p', hp', eD, -, heD⟩ := exists_lift W.property ⟨p, D, hp⟩ Ψ
  obtain ⟨e₂, he₂⟩ := exists_comp W.property (x := P₀) (y := ⟨p, D, hp⟩) (z := ⟨p', D₀, hp'⟩) eW eD
  rw [heD, hom_eq_of_edge (x := P₀) (y := ⟨p, D, hp⟩) heW] at he₂
  have hpush : ∀ (η : W ⟶ Z) (q : R ⟶ D₀) (i' : R ⟶ D) (e₁ : Edge z ((Hom.points η).app _ p)),
      hom (x := zP) (y := (⟨p, D, hp⟩ : DiscretePoint W.proj).map (Hom.points η)
        (Hom.points_proj η)) e₁ = i' → i' ≫ Ψ = q →
      ∃ c : Edge z ((Hom.points η).app _ p'), hom (x := zP)
        (y := (⟨p', D₀, hp'⟩ : DiscretePoint W.proj).map (Hom.points η) (Hom.points_proj η)) c =
          q := by
    intro η q i' e₁ h₁ hq'
    obtain ⟨c, hc⟩ := exists_comp Z.property (x := zP)
      (y := (⟨p, D, hp⟩ : DiscretePoint W.proj).map (Hom.points η) (Hom.points_proj η))
      (z := (⟨p', D₀, hp'⟩ : DiscretePoint W.proj).map (Hom.points η) (Hom.points_proj η))
      e₁ (eD.map (Hom.points η))
    refine ⟨c, hc.trans ?_⟩
    rw [h₁, hom_map (x := ⟨p, D, hp⟩) (y := ⟨p', D₀, hp'⟩) eD _ (Hom.points_proj η), heD]
    exact hq'
  obtain ⟨a', ha'⟩ := hpush (fibreProduct.fst φ ψ) q₁ i a ha hΨ₁
  obtain ⟨b', hb'⟩ := hpush (fibreProduct.snd φ ψ) q₂ j b hb hΨ₂
  obtain ⟨e₃, he₃⟩ :=
    exists_edge_vertical_fibreProduct hzR hv hp₀ hp' a₀ b₀ a' b' ha'.symm hb'.symm
  obtain ⟨e₂', he₂', -⟩ := exists_edge_over W.property (x := P₀) (y := ⟨p', D₀, hp'⟩) e₂
  obtain ⟨u₂, -, hu₂⟩ := exists_edge_pullbackSimplex _ hp₀ hp' e₂' he₂'
  obtain ⟨u₃, -, hu₃⟩ := exists_edge_pullbackSimplex _ hp₀ hp' e₃ he₃
  have hχΨ : χ ≫ Ψ = 𝟙 D₀ := he₂.symm.trans (InfinityCat.mk₁_injective
    (hu₂.symm.trans ((SSet.map_edge_eq_of_isStronglyInitial _ hv₀ u₂ u₃).trans hu₃)))
  have : IsIso χ := ⟨Ψ, hχΨ, hΨχ⟩
  obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_iff_edge e).2 (hsnd.isInvertibleEdge_of_map
    (hχ ▸ (InfinityCat.isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_edgeMk_of_isIso χ)))).nonempty_invStruct
  exact hv₀.of_invStruct I

include hz hv hvR af haf ag hag in
/-- **The points over ordinary algebras are the maps out of the pushout.** -/
theorem exists_trivialFibration_fibreProduct_discrete {D : CommAlgCat.{u} k} {i j : R ⟶ D}
    (hD : IsPushout f g i j) {w : (fibreProduct φ ψ).points _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ (p : (fibreProduct φ ψ).points _⦋0⦌) (hp : (fibreProduct φ ψ).proj.app _ p = discreteVertex D)
      (a : Edge z (fstPoint ⟨p, D, hp⟩).pt) (b : Edge z (sndPoint ⟨p, D, hp⟩).pt)
      (e : Limits.pullback (fibreProduct φ ψ).proj (animatedAlgebras.ofAlgebraFunctor k) ⟶
        (ClassicalPrestack.ofFunctor (coyoneda.obj (op D))).points),
      hom (x := ⟨z, R, hzR⟩) (y := fstPoint ⟨p, D, hp⟩) a = i ∧
      hom (x := ⟨z, R, hzR⟩) (y := sndPoint ⟨p, D, hp⟩) b = j ∧
      trivialFibrations e ∧
      e ≫ (ClassicalPrestack.ofFunctor (coyoneda.obj (op D))).pointsProjection =
        Limits.pullback.snd _ _ ∧
      e.app _ (pullbackSimplex p (nerveEquiv.symm D) hp) =
        ComposableArrows.mk₀ ((coyoneda.obj (op D)).elementsMk D (𝟙 D)) := by
  obtain ⟨p, hp, a, b, ha, hb, hi⟩ :=
    exists_isStronglyInitial_fibreProduct_discrete f g hzR hvR hz hv af haf ag hag hD hw
  obtain ⟨e, he, hed, hev⟩ := exists_trivialFibration_elements_of_isStronglyInitial
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ (fibreProduct φ ψ).property)
    D hi (snd_pullbackSimplex _ _ _)
  exact ⟨p, hp, a, b, e, ha, hb, he, hed, hev⟩

end DerivedGeometry.Prestack

end
