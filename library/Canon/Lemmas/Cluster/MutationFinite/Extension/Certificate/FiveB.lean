import Canon.Lemmas.Cluster.MutationFinite.Extension.Certificate.FiveA

/-!
# Certificate for weight 5, part 2

Windows that exclude a vertex of least weight 5, with the reasons for their successors, each
list checked by the kernel.
-/

namespace Cluster.Quiv.Certificate

/-- Lines 115 to 125 of the certificate for weight 5. -/
def lines5_12 : List Line := [
  ⟨6, 2135987035920910082510813795406868310126709135131527570021684223259182952477735821142299768787216,
    2232848, 51539607552, .around 1, [
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .part 5 12 9217, .part 5 12 9217, .part 5 12 9217, .part 5 12 9217,
      .small 0 4, .small 0 4]⟩,
  ⟨6, 2135987035920910082510813795406868310126709135131527570021684223259182952477735821142299768787216,
    2232848, 17179869184, .between 1 3, [
      .earlier 12 0 5517840 false, .small 0 1, .part 6 3 49, .small 0 1, .small 0 1, .small 0 1,
      .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 6 3 49,
      .part 6 3 49, .part 6 3 49, .part 5 12 9217, .part 5 12 9217, .part 6 3 49, .part 6 3 49]⟩,
  ⟨6, 2135987035920910084363487223203927848179550597805857742194926986475735560210943750278365451391248,
    2167312, 51539607552, .between 2 3, [
      .part 8 8 8211, .part 10 4 8211, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211,
      .part 10 4 8211, .part 8 7 4146, .part 8 7 4146]⟩,
  ⟨6, 2135987035920910084363487223203927848179550597805857742194926986475735560210943750278365451391248,
    2167312, 17179869184, .between 1 3, [
      .earlier 12 2 5517840 false, .part 6 3 19, .small 0 1, .part 6 3 19, .part 6 3 19,
      .part 6 3 19, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19,
      .small 0 1, .small 0 1, .small 0 1]⟩,
  ⟨7, 630432099142311667398600628638218730963786642122854120309490638532483586939783365045548439263149706799774091695886608,
    19010064, 51539607552, .between 2 3, [
      .part 8 8 8211, .part 10 4 8211, .part 8 7 4146, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146,
      .part 8 7 4146, .part 8 7 4146, .part 8 7 4146]⟩,
  ⟨7, 630432099142311667398600628638218730963786642122854120309490638532483586939783365045548439263149706799774091695886608,
    19010064, 17179869184, .between 1 3, [
      .earlier 12 4 106181136 false, .part 6 3 19, .small 0 1, .part 6 3 19, .part 6 3 19,
      .part 6 3 19, .part 6 3 19, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19,
      .part 6 3 19, .part 6 3 19, .part 6 3 19, .part 6 3 19, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .part 6 3 19, .part 6 3 19, .part 5 12 9219, .part 5 12 9219]⟩,
  ⟨6, 2135987035920910556795211311454004765073463730717198137015541413722933259304925737169107948671248,
    2167312, 51539607552, .between 2 3, [
      .part 8 8 8241, .part 8 7 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241,
      .part 8 7 8241, .part 11 5 8241, .part 11 5 8241]⟩,
  ⟨6, 2135987035920910556795211311454004765073463730717198137015541413722933259304925737169107948671248,
    2167312, 17179869184, .between 1 3, [
      .earlier 12 6 5517840 false, .small 0 1, .part 6 3 49, .small 0 1, .small 0 1, .small 0 1,
      .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 6 3 49,
      .part 6 3 49, .part 6 3 49]⟩,
  ⟨7, 161390617380431786853497084237224163055689122865621876420226336492925607903622596348576093763270577210386435616790286608,
    19010064, 51539607552, .between 2 3, [
      .part 8 8 8241, .part 8 7 8241, .part 11 5 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .part 8 7 8241, .part 8 7 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241]⟩,
  ⟨7, 161390617380431786853497084237224163055689122865621876420226336492925607903622596348576093763270577210386435616790286608,
    19010064, 17179869184, .between 1 3, [
      .earlier 12 8 106181136 false, .small 0 1, .part 6 3 49, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49,
      .part 6 3 49, .part 6 3 49, .part 6 3 49, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 6 3 49, .part 6 3 49, .part 6 3 49,
      .part 6 3 49, .part 5 12 9217, .part 5 12 9217, .part 6 3 49, .part 6 3 49]⟩,
  ⟨6, 2135987035920910082510813795406868310026275507365340677800311592487860289820098134030875216580880,
    2236960, 17179869184, .between 1 3, [
      .earlier 11 7 5517840 false, .earlier 11 9 5517840 false, .earlier 12 1 5517840 false,
      .earlier 12 3 5517840 false, .earlier 12 3 4534800 false, .earlier 12 5 106181136 false,
      .earlier 12 7 5517840 false, .earlier 12 7 4534800 false, .earlier 12 9 106181136 false,
      .earlier 12 7 5517840 false, .earlier 12 7 4534800 false, .earlier 12 9 106181136 false,
      .earlier 12 3 5517840 false, .earlier 12 3 4534800 false, .earlier 12 5 106181136 false,
      .earlier 12 3 5517840 false, .earlier 12 3 4534800 false, .earlier 12 5 106181136 false,
      .earlier 12 7 5517840 false, .earlier 12 7 4534800 false, .earlier 12 9 106181136 false,
      .part 8 8 8211, .part 8 8 8211, .part 8 8 8211, .part 8 8 8211, .small 0 1, .small 0 1,
      .part 11 5 13313, .part 11 5 13569, .small 0 1, .small 0 1, .small 0 1, .part 11 5 13313,
      .part 11 5 13569, .small 0 1, .part 8 8 8241, .part 8 8 8241, .part 8 8 8241, .part 8 8 8241,
      .part 6 0 16403, .part 6 0 20499, .small 0 1, .small 0 1, .small 0 1, .part 6 0 16403,
      .part 6 0 20499, .small 0 1, .small 0 1, .small 0 1, .part 5 12 9217, .part 5 12 9217,
      .part 8 8 8241, .part 8 8 8241, .part 8 8 8241, .part 8 8 8241, .part 8 8 8241,
      .part 8 8 8241, .part 8 8 8241, .part 8 8 8241, .part 6 1 21507, .part 6 1 21507,
      .part 8 8 8211, .part 8 8 8211, .part 8 8 8211, .part 8 8 8211, .part 8 8 8211,
      .part 8 8 8211, .part 8 8 8211, .part 8 8 8211, .part 6 0 20499, .part 6 0 16403,
      .part 6 0 16403, .part 6 0 20499, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .part 11 5 13569, .small 0 1, .part 11 5 13313, .small 0 1, .part 11 5 13313,
      .part 11 5 13569, .small 0 1, .part 6 0 20499, .part 6 0 16403, .part 6 0 16403,
      .part 6 0 20499, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 11 5 13569,
      .small 0 1, .part 11 5 13313, .small 0 1, .part 11 5 13313, .part 11 5 13569, .small 0 1,
      .small 0 1, .small 0 1, .part 8 8 8211, .part 8 8 8211, .part 8 8 8211, .part 8 8 8211,
      .small 0 1, .small 0 1, .part 8 8 8211, .part 8 8 8211, .part 8 8 8211, .part 8 8 8211,
      .part 8 8 8241, .part 8 8 8241, .part 8 8 8241, .part 8 8 8241, .part 5 12 9219,
      .part 5 12 9219, .part 8 8 8241, .part 8 8 8241, .part 8 8 8241, .part 8 8 8241,
      .part 5 12 9219, .part 5 12 9219]⟩]

/-- The windows up to chunk 12 of the certificate for weight 5. -/
def known5_12 : List (List State) := known5_11 ++ [lines5_12.map Line.state]

/-- Chunk 12 of the certificate for weight 5 passes the check. -/
theorem check5_12 : chunkOK 5 parts known5_11 [] lines5_12 = true := by
  decide +kernel

/-- Lines 126 to 135 of the certificate for weight 5. -/
def lines5_13 : List Line := [
  ⟨6, 2135987035920910082510813795406868310026275507365340677800311592487860289824820500513744861794576,
    2236688, 17179869184, .between 1 3, [
      .earlier 11 8 5514000 false, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 5 13 16402,
      .part 5 13 16402, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 11 16433,
      .part 11 11 16433, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨6, 2135987035920910082510813795406868310026275507365340677800311592487860289824820500513744861794576,
    2236688, 0, .between 1 2, [
      .earlier 13 0 5517840 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1,
      .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 8 7 4146,
      .small 0 1, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 5 12 13314,
      .part 8 7 4146, .part 5 12 13314]⟩,
  ⟨6, 2135987035920910082510813795406868310126709135131527571415480798167346898828440579665692008124688,
    2232592, 51539607552, .between 2 3, [
      .part 11 7 8241, .part 6 3 35, .part 8 7 12306, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35, .part 6 3 35,
      .part 6 3 35, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 6 3 35, .part 6 3 35,
      .part 8 7 12306, .part 8 7 12306]⟩,
  ⟨6, 2135987035920910082510813795406868310126709135131527571415480798167346898828440579665692008124688,
    2232592, 17179869184, .between 1 3, [
      .earlier 13 2 5517840 false, .part 8 7 4131, .part 6 3 49, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 6 3 49,
      .part 6 3 49, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131,
      .part 8 7 4131, .part 6 3 49, .part 6 3 49, .part 6 3 49, .part 8 7 4131, .part 8 7 4131,
      .part 6 3 49, .part 6 3 49]⟩,
  ⟨6, 2135987035920910082510813795406868310126709135131527571415480798167346898828440579665692008124688,
    2232592, 0, .between 1 2, [
      .earlier 13 3 5517840 false, .part 6 3 18, .part 8 7 8241, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .small 0 1, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241,
      .small 0 1, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .small 0 1, .part 8 7 8241, .part 8 7 8241, .part 8 7 8241, .part 6 3 18, .part 6 3 18,
      .part 8 7 8241, .part 8 7 8241]⟩,
  ⟨6, 2135987035920910558647884739251063893357103907349008090589941027004268505668045480132049788473616,
    2101264, 17179869184, .between 1 3, [
      .part 10 4 12306, .part 11 6 306, .part 11 6 786, .part 11 6 306, .part 11 6 306,
      .part 11 6 786, .part 11 6 786, .part 11 6 786, .part 11 6 786, .part 11 6 306,
      .part 11 6 306, .part 11 6 306, .part 11 6 306, .part 11 6 786, .part 11 6 786]⟩,
  ⟨6, 548948668231674012594294808110676201241464945460739121504924214105407683635647167877333197529288976,
    1056784, 17179869184, .between 1 3, [
      .part 8 8 12306, .part 11 5 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306]⟩,
  ⟨7, 10086913586276986678345570252672687986853668966191429193893473346273315763158179090405772768660475721340719048675037456,
    18882576, 17179869184, .between 1 3, [
      .part 8 8 12306, .part 11 5 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306,
      .part 11 5 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 12306, .part 8 7 12306,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 11 5 12306,
      .part 11 5 12306, .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨6, 2135987035920910084363487223203927436803411267504347225753376545668732455991860117288716442013968,
    2171152, 17179869184, .around 4, [
      .part 11 11 16402, .part 10 5 65, .part 5 13 16402, .part 11 11 16402, .part 11 11 16402,
      .part 11 11 16402, .small 0 1, .small 0 2, .part 11 11 16402, .part 11 11 16402,
      .part 11 11 16402, .part 10 5 65, .part 10 5 65, .part 10 5 65, .part 5 13 16402,
      .part 5 13 16402, .part 5 13 16402, .part 5 13 16433, .earlier 13 5 5517840 false,
      .part 11 11 16402, .part 11 11 16402, .part 5 13 17665, .earlier 13 6 5517840 false,
      .part 11 11 16402, .part 11 11 16402, .small 0 1, .earlier 13 7 106181136 false,
      .part 11 11 16402, .part 11 11 16402, .part 11 11 16402, .part 5 13 16433, .part 5 13 17665,
      .small 0 1, .earlier 13 5 5517840 false, .earlier 13 6 5517840 false,
      .earlier 13 7 106181136 false, .part 10 5 65, .part 5 13 16402, .part 11 11 16402,
      .part 11 11 16402, .part 10 5 65, .part 5 13 16402, .part 11 11 16402, .part 11 11 16402,
      .part 10 5 65, .part 5 13 16402, .part 11 11 16402, .part 11 11 16402, .part 11 11 16402,
      .part 10 5 65, .part 10 5 65, .part 10 5 65, .part 5 13 16402, .part 5 13 16402,
      .part 5 13 16402, .part 5 13 16433, .earlier 13 5 5517840 false, .part 11 11 16402,
      .part 11 11 16402, .part 5 13 17665, .earlier 13 6 5517840 false, .part 11 11 16402,
      .part 11 11 16402, .small 0 1, .earlier 13 7 106181136 false, .part 11 11 16402,
      .part 11 11 16402, .part 11 11 16402, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306,
      .part 8 8 12306, .part 11 5 12306, .part 11 5 12306, .part 8 7 4131, .part 8 7 4131,
      .part 8 8 12306, .part 8 8 12306, .part 8 7 12306, .part 8 7 12306, .part 10 4 12306,
      .part 10 4 12306, .part 8 8 12306, .part 8 8 12306]⟩,
  ⟨6, 2135987035920910084363487223203927436803411267504347225753376545668732455991860117288716442013968,
    2171152, 0, .between 1 2, [
      .earlier 13 8 5517840 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1,
      .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 8 7 4146,
      .small 0 1, .small 0 1, .small 0 1, .part 6 3 18, .part 6 3 18, .part 8 7 4146,
      .part 8 7 4146]⟩]

/-- The windows up to chunk 13 of the certificate for weight 5. -/
def known5_13 : List (List State) := known5_12 ++ [lines5_13.map Line.state]

/-- Chunk 13 of the certificate for weight 5 passes the check. -/
theorem check5_13 : chunkOK 5 parts known5_12 [] lines5_13 = true := by
  decide +kernel

/-- Lines 136 to 137 of the certificate for weight 5. -/
def lines5_14 : List Line := [
  ⟨7, 630432099142311667398600628638218730963786642122854014997198969975296894730746452198955644601127348551400338237690128,
    19013904, 17179869184, .around 6, [
      .small 0 6, .part 5 0 97, .part 2 2 24594, .small 0 6, .small 0 6, .small 0 6, .small 0 6,
      .part 5 11 24594, .part 3 6 38, .small 0 6, .small 0 6, .small 0 6, .small 0 6, .part 5 0 97,
      .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 2 2 24594, .part 2 2 24594, .part 2 2 24594,
      .part 2 2 24594, .part 5 11 24594, .part 3 6 38, .small 0 6, .small 0 6, .small 0 6,
      .part 5 11 24594, .part 3 6 38, .small 0 6, .small 0 6, .small 0 6, .part 5 11 24594,
      .part 3 6 38, .small 0 6, .small 0 6, .small 0 6, .part 5 11 24594, .part 3 6 38, .small 0 6,
      .small 0 6, .small 0 6, .small 0 6, .part 5 11 24594, .part 5 11 24594, .part 5 11 24594,
      .part 5 11 24594, .part 3 6 38, .part 3 6 38, .part 3 6 38, .part 3 6 38, .part 5 0 97,
      .part 2 2 24594, .small 0 6, .small 0 6, .small 0 6, .part 5 0 97, .part 2 2 24594,
      .small 0 6, .small 0 6, .small 0 6, .part 5 0 97, .part 2 2 24594, .small 0 6, .small 0 6,
      .small 0 6, .part 5 0 97, .part 2 2 24594, .small 0 6, .small 0 6, .small 0 6, .small 0 6,
      .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 5 0 97, .part 2 2 24594, .part 2 2 24594,
      .part 2 2 24594, .part 2 2 24594, .part 5 11 24594, .part 3 6 38, .small 0 6, .small 0 6,
      .small 0 6, .part 5 11 24594, .part 3 6 38, .small 0 6, .small 0 6, .small 0 6,
      .part 5 11 24594, .part 3 6 38, .small 0 6, .small 0 6, .small 0 6, .part 5 11 24594,
      .part 3 6 38, .small 0 6, .small 0 6, .small 0 6, .small 0 6, .part 8 8 12306,
      .part 8 8 12306, .part 8 8 12306, .part 0 10 16402, .part 8 8 12306, .part 0 10 16402,
      .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 0 10 16402, .part 8 8 12306,
      .part 0 10 16402, .part 11 5 12306, .part 11 5 12306, .part 11 5 12306, .part 8 2 21542,
      .part 11 5 12306, .part 8 2 21542, .part 8 7 4131, .part 8 7 4131, .part 8 7 4131,
      .part 12 0 9542, .part 8 7 4131, .part 12 0 9542, .part 0 10 16402, .part 0 10 16402,
      .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306,
      .part 8 8 12306, .part 8 8 12306, .part 0 10 16402, .part 8 8 12306, .part 0 10 16402,
      .part 8 7 12306, .part 8 7 12306, .part 8 7 12306, .part 5 13 16402, .part 8 7 12306,
      .part 5 13 16402, .part 10 4 12306, .part 10 4 12306, .part 10 4 12306, .part 6 0 16402,
      .part 10 4 12306, .part 6 0 16402, .part 0 10 16402, .part 0 10 16402, .part 8 8 12306,
      .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306, .part 8 8 12306,
      .part 8 8 12306, .part 0 10 16402, .part 8 8 12306, .part 0 10 16402]⟩,
  ⟨7, 630432099142311667398600628638218730963786642122854014997198969975296894730746452198955644601127348551400338237690128,
    19013904, 0, .between 1 2, [
      .earlier 14 0 106181136 false, .part 6 3 18, .small 0 1, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1, .small 0 1, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 8 7 4146, .small 0 1, .small 0 1, .small 0 1,
      .small 0 1, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18, .part 6 3 18,
      .part 6 3 18, .part 8 7 4146, .part 8 7 4146, .part 8 7 4146, .part 5 12 13314,
      .part 8 7 4146, .part 5 12 13314]⟩]

/-- The windows up to chunk 14 of the certificate for weight 5. -/
def known5_14 : List (List State) := known5_13 ++ [lines5_14.map Line.state]

/-- Chunk 14 of the certificate for weight 5 passes the check. -/
theorem check5_14 : chunkOK 5 parts known5_13 [] lines5_14 = true := by
  decide +kernel

/-- Lines 138 to 143 of the certificate for weight 5. -/
def lines5_15 : List Line := [
  ⟨6, 2135987035920910082510813795406868310026275507365340677800311592487860289820098134030875216580880,
    2236960, 0, .between 1 2, [
      .earlier 12 10 5517840 false, .earlier 13 1 5517840 false, .earlier 13 1 5517600 false,
      .earlier 13 4 5517840 false, .earlier 13 9 5517840 false, .earlier 13 9 4534800 false,
      .earlier 14 1 106181136 false, .earlier 13 4 5514000 false, .earlier 13 9 5517600 false,
      .earlier 13 9 4534560 false, .earlier 14 1 106180896 false, .earlier 13 4 5514000 false,
      .earlier 13 9 5517600 false, .earlier 13 9 4534560 false, .earlier 14 1 106180896 false,
      .earlier 13 4 5517840 false, .earlier 13 9 5517840 false, .earlier 13 9 4534800 false,
      .earlier 14 1 106181136 false, .earlier 13 4 5517840 false, .earlier 13 9 5517840 false,
      .earlier 13 9 4534800 false, .earlier 14 1 106181136 false, .earlier 13 4 5514000 false,
      .earlier 13 9 5517600 false, .earlier 13 9 4534560 false, .earlier 14 1 106180896 false,
      .part 11 5 12306, .small 0 2, .small 0 2, .part 11 5 12306, .small 0 2, .small 0 2,
      .part 11 5 12321, .small 0 1, .small 0 1, .part 11 5 8241, .part 11 5 9217, .part 11 5 9473,
      .small 0 1, .part 11 5 12321, .small 0 1, .small 0 1, .part 11 5 8241, .part 11 5 9217,
      .part 11 5 9473, .small 0 1, .part 10 4 12321, .part 6 0 16417, .part 6 0 20513,
      .part 10 4 12321, .part 6 0 16417, .part 6 0 20513, .part 10 4 12306, .part 6 0 16402,
      .part 6 0 20498, .part 10 4 8211, .small 0 1, .small 0 1, .small 0 1, .part 10 4 12306,
      .part 6 0 16402, .part 6 0 20498, .part 10 4 8211, .small 0 1, .small 0 1, .small 0 1,
      .part 6 0 16433, .part 6 0 20529, .part 6 0 16433, .part 6 1 21505, .part 6 0 20529,
      .part 6 1 21505, .part 6 0 16417, .part 6 0 20513, .part 10 4 12321, .part 6 0 20513,
      .part 10 4 12321, .part 6 0 16417, .part 10 4 12321, .part 6 0 16417, .part 6 0 20513,
      .part 6 0 16417, .part 6 0 20513, .part 10 4 12321, .part 6 0 20513, .part 10 4 12321,
      .part 6 0 16417, .part 10 4 12321, .part 6 0 16417, .part 6 0 20513, .part 6 0 16434,
      .part 6 0 20530, .part 6 0 16434, .part 6 1 21506, .part 6 0 20530, .part 6 1 21506,
      .part 6 0 16419, .part 6 0 20515, .part 11 5 12306, .small 0 2, .part 11 5 12306, .small 0 2,
      .part 11 5 12306, .small 0 2, .small 0 2, .part 6 0 16419, .part 6 0 20515, .part 11 5 12306,
      .small 0 2, .part 11 5 12306, .small 0 2, .part 11 5 12306, .small 0 2, .small 0 2,
      .part 6 0 16402, .part 6 0 20498, .part 10 4 12306, .part 6 0 20498, .part 10 4 12306,
      .part 6 0 16402, .part 10 4 12306, .part 6 0 16402, .part 6 0 20498, .part 6 0 16403,
      .part 6 0 20499, .part 11 5 12321, .small 0 1, .part 11 5 12321, .small 0 1,
      .part 11 5 12321, .small 0 1, .small 0 1, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 11 5 8241, .part 11 5 9473, .small 0 1, .part 11 5 8241, .part 11 5 9217, .small 0 1,
      .part 11 5 8241, .part 11 5 9217, .part 11 5 9473, .small 0 1, .part 6 0 16402,
      .part 6 0 20498, .part 10 4 12306, .part 6 0 20498, .part 10 4 12306, .part 6 0 16402,
      .part 10 4 12306, .part 6 0 16402, .part 6 0 20498, .part 6 0 16403, .part 6 0 20499,
      .part 11 5 12321, .small 0 1, .part 11 5 12321, .small 0 1, .part 11 5 12321, .small 0 1,
      .small 0 1, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 11 5 8241,
      .part 11 5 9473, .small 0 1, .part 11 5 8241, .part 11 5 9217, .small 0 1, .part 11 5 8241,
      .part 11 5 9217, .part 11 5 9473, .small 0 1, .part 11 5 12306, .part 11 5 12306,
      .part 11 7 8241, .part 11 7 8241, .part 11 7 8241, .part 11 7 8241, .part 11 5 12306,
      .part 11 5 12306, .part 11 7 8241, .part 11 7 8241, .part 11 7 8241, .part 11 7 8241,
      .part 11 7 12321, .part 11 7 12321, .part 11 7 12321, .part 10 4 12321, .part 11 7 12321,
      .part 10 4 12321, .part 11 7 12321, .part 11 7 12321, .part 11 7 12321, .part 10 4 12321,
      .part 11 7 12321, .part 10 4 12321, .part 11 5 12321, .part 11 5 12321, .part 11 7 12321,
      .part 11 7 12321, .part 11 7 12321, .part 11 7 12321, .part 11 5 8241, .part 11 5 8241,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .small 0 1, .part 10 4 8211, .small 0 1, .part 11 7 8241,
      .part 11 7 8241, .part 10 4 12306, .part 11 5 12306, .part 10 4 12306, .part 11 5 12306,
      .part 10 4 12306, .part 10 4 12306, .part 11 5 12306, .part 8 8 12306, .part 11 5 12306,
      .part 8 8 12306, .part 11 7 8241, .part 11 7 8241, .part 10 4 12306, .part 11 5 12306,
      .part 10 4 12306, .part 11 5 12306, .part 10 4 12306, .part 10 4 12306, .part 11 5 12306,
      .part 8 8 12306, .part 11 5 12306, .part 8 8 12306, .part 11 5 12321, .part 11 5 12321,
      .part 11 7 12321, .part 11 7 12321, .part 11 7 12321, .part 11 7 12321, .part 11 5 8241,
      .part 11 5 8241, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .part 10 4 8211,
      .part 10 4 8211, .part 10 4 8211, .part 10 4 8211, .small 0 1, .part 10 4 8211, .small 0 1,
      .part 11 7 8241, .part 11 7 8241, .part 10 4 12306, .part 11 5 12306, .part 10 4 12306,
      .part 11 5 12306, .part 10 4 12306, .part 10 4 12306, .part 11 5 12306, .part 8 8 12306,
      .part 11 5 12306, .part 8 8 12306, .part 11 7 8241, .part 11 7 8241, .part 10 4 12306,
      .part 11 5 12306, .part 10 4 12306, .part 11 5 12306, .part 10 4 12306, .part 10 4 12306,
      .part 11 5 12306, .part 8 8 12306, .part 11 5 12306, .part 8 8 12306, .part 11 7 8241,
      .part 11 7 8241, .part 11 7 8241, .part 10 4 12306, .part 11 7 8241, .part 10 4 12306,
      .part 11 7 12321, .part 11 7 12321, .part 10 4 12321, .part 11 5 12321, .part 10 4 12321,
      .part 11 5 12321, .part 10 4 12321, .part 10 4 12321, .part 11 5 12321, .part 8 8 12321,
      .part 11 5 12321, .part 8 8 12321, .part 11 7 12321, .part 11 7 12321, .part 10 4 12321,
      .part 11 5 12321, .part 10 4 12321, .part 11 5 12321, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12321, .part 8 8 12321, .part 11 5 12321, .part 8 8 12321, .part 10 4 8211,
      .part 10 4 8211, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 5 12 13314, .part 11 5 8241,
      .part 5 12 13314, .part 11 7 8241, .part 11 7 8241, .part 11 7 8241, .part 10 4 12306,
      .part 11 7 8241, .part 10 4 12306, .part 11 7 12321, .part 11 7 12321, .part 10 4 12321,
      .part 11 5 12321, .part 10 4 12321, .part 11 5 12321, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12321, .part 8 8 12321, .part 11 5 12321, .part 8 8 12321, .part 11 7 12321,
      .part 11 7 12321, .part 10 4 12321, .part 11 5 12321, .part 10 4 12321, .part 11 5 12321,
      .part 10 4 12321, .part 10 4 12321, .part 11 5 12321, .part 8 8 12321, .part 11 5 12321,
      .part 8 8 12321, .part 10 4 8211, .part 10 4 8211, .part 11 5 8241, .part 11 5 8241,
      .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241, .part 11 5 8241,
      .part 5 12 13314, .part 11 5 8241, .part 5 12 13314]⟩,
  ⟨5, 115792089237316195423570985008687907853269984665640564039457584007913129644304,
    139808, 0, .neighbour, [
      .earlier 9 0 4534800 false, .earlier 15 0 5517840 false]⟩,
  ⟨5, 1208925819614629174841616,
    74256, 0, .between 1 4, [
      .part 10 5 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516,
      .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨5, 1852673427797059126777135760139006525652319754650249024631321344126610074374416,
    74256, 0, .between 1 4, [
      .part 12 3 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516,
      .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨5, 29642774844752946028434172162224104410442560592274719410725481319359298654048528,
    74000, 0, .between 1 4, [
      .part 10 5 260, .part 12 3 516, .part 12 3 516, .part 6 3 33, .part 12 3 516, .part 12 3 516,
      .part 9 1 772, .part 12 3 516, .part 12 3 516, .part 9 1 772, .part 12 3 516, .part 12 3 516,
      .part 6 3 33, .part 12 3 516, .part 12 3 516, .part 6 3 33, .part 12 3 516, .part 12 3 516,
      .part 9 1 772, .part 12 3 516, .part 12 3 516]⟩,
  ⟨6, 34175792574734682735126111406779766300012448827638109469580106483875593851974783301499847891357968,
    1122832, 0, .between 1 4, [
      .part 10 5 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12306, .part 11 5 12306]⟩]

/-- The windows up to chunk 15 of the certificate for weight 5. -/
def known5_15 : List (List State) := known5_14 ++ [lines5_15.map Line.state]

/-- Chunk 15 of the certificate for weight 5 passes the check. -/
theorem check5_15 : chunkOK 5 parts known5_14 [] lines5_15 = true := by
  decide +kernel

/-- Lines 144 to 155 of the certificate for weight 5. -/
def lines5_16 : List Line := [
  ⟨6, 139984046386112763159841995208955564441729620712925734937774971129991642197804033220762804006345117968,
    1122832, 0, .between 1 4, [
      .part 12 3 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨5, 135440,
    139808, 0, .between 1 4, [
      .part 9 1 260, .earlier 15 2 274960 false, .earlier 15 3 274960 false,
      .earlier 15 4 274960 false, .earlier 15 4 271120 false, .earlier 15 5 5517840 false,
      .earlier 15 4 274720 false, .earlier 15 4 270640 false, .earlier 16 0 5517840 false,
      .earlier 15 4 274720 false, .earlier 15 4 270640 false, .earlier 16 0 5517840 false,
      .earlier 15 4 274960 false, .earlier 15 4 271120 false, .earlier 15 5 5517840 false,
      .earlier 15 4 274960 false, .earlier 15 4 271120 false, .earlier 15 5 5517840 false,
      .earlier 15 4 274720 false, .earlier 15 4 270640 false, .earlier 16 0 5517840 false,
      .part 9 1 516, .part 9 1 772, .part 9 1 516, .part 9 1 772, .part 12 3 516, .part 12 3 772,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 12 3 772, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 9 1 772, .part 9 1 516, .part 9 1 772,
      .part 10 5 516, .part 10 5 772, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 10 5 772, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 10 4 12321,
      .part 10 4 12321, .part 9 1 772, .part 9 1 516, .part 9 1 516, .part 9 1 772, .part 9 1 772,
      .part 9 1 516, .part 9 1 516, .part 9 1 772, .part 11 5 12306, .part 11 5 12306,
      .part 9 1 772, .part 9 1 516, .part 9 1 516, .part 9 1 772, .part 9 1 772, .part 9 1 516,
      .part 9 1 516, .part 9 1 772, .part 11 5 12321, .part 11 5 8241, .part 10 5 516,
      .part 10 5 772, .part 10 4 12306, .part 10 4 8211, .part 12 3 516, .part 12 3 772,
      .part 12 3 516, .part 12 3 516, .part 10 5 516, .part 9 1 516, .part 10 5 516, .part 9 1 516,
      .part 9 1 516, .part 11 5 12321, .part 11 5 8241, .part 10 5 516, .part 10 5 772,
      .part 10 4 12306, .part 10 4 8211, .part 12 3 516, .part 12 3 772, .part 12 3 516,
      .part 12 3 516, .part 10 5 516, .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516,
      .part 11 5 12306, .part 11 5 12306, .part 10 4 8211, .part 10 4 12306, .part 10 4 8211,
      .part 10 4 12306, .part 11 5 12306, .part 11 5 12306, .part 10 4 8211, .part 10 4 12306,
      .part 10 4 8211, .part 10 4 12306, .part 11 5 12321, .part 11 5 8241, .part 11 5 12321,
      .part 11 5 8241, .part 10 4 12321, .part 10 4 12321, .part 11 5 12321, .part 11 5 8241,
      .part 11 5 12321, .part 11 5 8241, .part 10 4 12321, .part 10 4 12321]⟩,
  ⟨5, 231584178474632390847141970017375815706539969331281129287840987630455433990416,
    74256, 0, .between 2 4, [
      .part 9 3 576, .part 9 3 832, .part 12 3 576, .part 9 3 320, .part 12 3 832, .part 9 3 832,
      .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576,
      .part 12 3 576, .part 9 3 320, .part 12 3 832, .part 9 3 832, .part 9 3 320, .part 12 3 832,
      .part 9 3 832, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 832,
      .part 12 3 832, .glue [21010, 274773], .glue [21010, 274773], .part 11 5 12306,
      .part 9 1 1344, .part 10 4 12321, .part 12 3 832, .part 11 5 12306, .part 9 1 1344,
      .part 10 4 12321, .part 12 3 832]⟩,
  ⟨5, 2084257606271691517624277730156382341358859723981530152710236512142436333523216,
    74256, 0, .between 1 4, [
      .part 12 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 12 6 65, .part 9 3 576, .part 9 3 576, .part 12 6 65, .part 9 3 576, .part 9 3 576,
      .part 12 3 576, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 12 6 65, .part 9 3 576, .part 9 3 576, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨5, 29874359023227578419281314132241480226149100561606000538804396487375124913197328,
    74000, 0, .between 2 4, [
      .part 12 3 576, .part 9 3 576, .part 12 6 66, .part 9 3 832, .part 9 3 576, .part 9 3 576,
      .part 6 3 33, .part 12 6 66, .part 12 6 66, .part 6 3 33, .part 12 6 66, .part 12 6 66,
      .part 9 3 832, .part 9 3 576, .part 9 3 576, .part 9 3 832, .part 9 3 576, .part 9 3 576,
      .part 6 3 33, .part 12 6 66, .part 12 6 66]⟩,
  ⟨6, 34175792574734682735357695585254398690859590797655485285286646453206874980053698469515674150506768,
    1122832, 0, .between 2 4, [
      .part 9 3 576, .part 9 3 832, .part 12 3 576, .part 9 3 320, .part 12 3 832, .part 12 7 1344,
      .part 9 3 832, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576,
      .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 9 3 320,
      .part 12 3 832, .part 12 7 1344, .part 9 3 832, .part 9 3 320, .part 12 3 832,
      .part 12 7 1344, .part 9 3 832, .part 12 3 576, .part 12 3 576, .part 12 3 576,
      .part 12 3 576, .part 12 3 832, .part 12 3 832, .part 9 1 1344, .part 9 1 1344,
      .part 11 5 12306, .part 12 7 1344, .part 9 1 1344, .part 10 4 12321, .part 12 3 832,
      .part 12 3 832, .part 11 5 12306, .part 12 7 1344, .part 9 1 1344, .part 10 4 12321,
      .part 12 3 832, .part 12 3 832]⟩,
  ⟨6, 139984046386112763159842226793134039074120467854895752313590677669960973478932112135930819832604266768,
    1122832, 0, .between 1 4, [
      .part 12 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 9 3 576, .part 12 6 65, .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 12 6 65,
      .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 12 6 65,
      .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12306, .part 11 5 12306]⟩,
  ⟨5, 231584178474632390847141970017375815706539969331281128078915168015826259284240,
    139808, 0, .between 1 4, [
      .part 9 3 320, .earlier 16 2 274960 false, .earlier 16 3 274960 false,
      .earlier 16 4 274960 false, .earlier 16 4 271120 false, .earlier 16 5 5517840 false,
      .earlier 16 4 274720 false, .earlier 16 4 270640 false, .earlier 16 6 5517840 false,
      .earlier 16 4 274720 false, .earlier 16 4 270640 false, .earlier 16 6 5517840 false,
      .earlier 16 4 274960 false, .earlier 16 4 271120 false, .earlier 16 5 5517840 false,
      .earlier 16 4 274960 false, .earlier 16 4 271120 false, .earlier 16 5 5517840 false,
      .earlier 16 4 274720 false, .earlier 16 4 270640 false, .earlier 16 6 5517840 false,
      .part 9 3 576, .part 9 3 832, .part 9 3 576, .part 9 3 832, .part 12 3 576, .part 12 3 832,
      .part 9 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 12 3 832, .part 9 3 320,
      .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 9 3 832, .part 9 3 576, .part 9 3 832,
      .small 0 1, .small 0 1, .part 12 3 576, .part 9 3 576, .part 9 3 576, .small 0 1, .small 0 1,
      .part 12 3 576, .part 9 3 576, .part 9 3 576, .part 10 4 12321, .part 10 4 12321,
      .part 9 3 832, .part 9 3 576, .part 9 3 576, .part 9 3 832, .part 9 3 832, .part 9 3 576,
      .part 9 3 576, .part 9 3 832, .part 11 5 12306, .part 11 5 12306, .part 9 3 832,
      .part 9 3 576, .part 9 3 576, .part 9 3 832, .part 9 3 832, .part 9 3 576, .part 9 3 576,
      .part 9 3 832, .part 11 5 12321, .part 11 5 8241, .small 0 1, .small 0 1, .part 10 4 12306,
      .part 10 4 8211, .part 12 3 576, .part 12 3 832, .part 12 3 576, .part 12 3 576,
      .part 9 3 320, .part 9 3 576, .part 9 3 320, .part 9 3 576, .part 9 3 576, .part 11 5 12321,
      .part 11 5 8241, .small 0 1, .small 0 1, .part 10 4 12306, .part 10 4 8211, .part 12 3 576,
      .part 12 3 832, .part 12 3 576, .part 12 3 576, .part 9 3 320, .part 9 3 576, .part 9 3 320,
      .part 9 3 576, .part 9 3 576, .part 11 5 12306, .part 11 5 12306, .part 10 4 8211,
      .part 10 4 12306, .part 10 4 8211, .part 10 4 12306, .part 11 5 12306, .part 11 5 12306,
      .part 10 4 8211, .part 10 4 12306, .part 10 4 8211, .part 10 4 12306, .part 11 5 12321,
      .part 11 5 8241, .part 11 5 12321, .part 11 5 8241, .part 10 4 12321, .part 10 4 12321,
      .part 11 5 12321, .part 11 5 8241, .part 11 5 12321, .part 11 5 8241, .part 10 4 12321,
      .part 10 4 12321]⟩,
  ⟨4, 4368,
    8736, 0, .neighbour, [
      .earlier 9 1 274960 false, .earlier 15 1 274960 false, .earlier 16 1 274960 false,
      .earlier 16 7 274960 false]⟩,
  ⟨5, 115792089237316195429848086744074588617105774088848230455559939452377164153104,
    139808, 0, .neighbour, [
      .earlier 15 0 4411920 false, .earlier 15 0 2184240 true]⟩,
  ⟨5, 6277101735386680763835789423207667625028175059093209350416,
    74256, 0, .between 1 4, [
      .part 10 5 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516,
      .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 6 0 12321, .part 6 0 12321,
      .part 6 3 772, .part 6 3 772]⟩,
  ⟨5, 1852673427797059126783412861874393206416155544073456691047423699571074108883216,
    74256, 0, .between 1 4, [
      .part 12 3 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516,
      .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 6 0 12321, .part 6 0 12321,
      .part 6 3 772, .part 6 3 772]⟩]

/-- The windows up to chunk 16 of the certificate for weight 5. -/
def known5_16 : List (List State) := known5_15 ++ [lines5_16.map Line.state]

/-- Chunk 16 of the certificate for weight 5 passes the check. -/
theorem check5_16 : chunkOK 5 parts known5_15 [] lines5_16 = true := by
  decide +kernel

/-- Lines 156 to 168 of the certificate for weight 5. -/
def lines5_17 : List Line := [
  ⟨5, 29642774844752946028440449263959491091206396381697927077141583674803762688557328,
    74000, 0, .between 1 4, [
      .part 10 5 260, .part 12 3 516, .part 12 3 516, .part 6 3 33, .part 12 3 516, .part 12 3 516,
      .part 3 6 772, .part 12 3 516, .part 12 3 516, .part 3 6 772, .part 12 3 516, .part 12 3 516,
      .part 6 3 33, .part 12 3 516, .part 12 3 516, .part 6 3 33, .part 12 3 516, .part 12 3 516,
      .part 3 6 772, .part 12 3 516, .part 12 3 516]⟩,
  ⟨5, 474284397516047136455053465325087244139979065610658280635900929958582696766734608,
    70160, 0, .between 1 4, [
      .part 10 5 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 10 5 49, .part 9 1 516,
      .part 10 5 516, .part 3 6 772, .part 9 1 516, .part 10 5 516, .part 3 6 772, .part 9 1 516,
      .part 12 3 516, .part 10 5 49, .part 9 1 516, .part 12 3 516, .part 10 5 49, .part 9 1 516,
      .part 10 5 516, .part 3 6 772, .part 9 1 516]⟩,
  ⟨6, 34175792574734682735126111406779766300018725929373496150343942273298801518390885656944311925866768,
    1122832, 0, .between 1 4, [
      .part 10 5 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 6 0 12321, .part 6 0 12321, .part 6 3 772,
      .part 6 3 772]⟩,
  ⟨5, 1852673427797059538159552192175903745158451183411082936806947971691954269454608,
    70160, 0, .between 1 4, [
      .part 12 3 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 3 6 772, .part 9 1 516,
      .part 10 5 516, .part 12 2 772, .part 9 1 516, .part 10 5 516, .part 12 2 772, .part 9 1 516,
      .part 12 3 516, .part 3 6 772, .part 9 1 516, .part 12 3 516, .part 3 6 772, .part 9 1 516,
      .part 10 5 516, .part 12 2 772, .part 9 1 516]⟩,
  ⟨6, 139984046386112763159841995208955564441729626990027470324455734965781065405470449323118248470379626768,
    1122832, 0, .between 1 4, [
      .part 12 3 260, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516,
      .part 9 1 516, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 6 0 12321, .part 6 0 12321, .part 6 3 772,
      .part 6 3 772]⟩,
  ⟨5, 6277101735386680763835789423207666416102355444464034644240,
    139808, 0, .between 1 4, [
      .part 9 1 260, .earlier 16 10 274960 false, .earlier 16 11 274960 false,
      .earlier 17 0 274960 false, .earlier 17 1 274960 false, .earlier 17 2 5517840 false,
      .earlier 17 0 274720 false, .earlier 17 3 274960 false, .earlier 17 4 5517840 false,
      .earlier 17 0 274720 false, .earlier 17 3 274960 false, .earlier 17 4 5517840 false,
      .earlier 17 0 274960 false, .earlier 17 1 274960 false, .earlier 17 2 5517840 false,
      .earlier 17 0 274960 false, .earlier 17 1 274960 false, .earlier 17 2 5517840 false,
      .earlier 17 0 274720 false, .earlier 17 3 274960 false, .earlier 17 4 5517840 false,
      .part 9 1 516, .part 3 6 772, .part 9 1 516, .part 3 6 772, .part 12 3 516, .part 12 3 260,
      .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 12 3 516, .part 12 3 260, .part 10 5 516,
      .part 9 1 516, .part 9 1 516, .part 9 1 516, .part 3 6 772, .part 9 1 516, .part 3 6 772,
      .part 10 5 516, .part 6 3 772, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 10 5 516,
      .part 6 3 772, .part 12 3 516, .part 9 1 516, .part 9 1 516, .part 6 0 12321,
      .part 6 0 12321, .part 3 6 772, .part 9 1 516, .part 9 1 516, .part 3 6 772, .part 3 6 772,
      .part 9 1 516, .part 9 1 516, .part 3 6 772, .part 6 3 772, .part 6 3 772, .part 3 6 772,
      .part 9 1 516, .part 9 1 516, .part 3 6 772, .part 3 6 772, .part 9 1 516, .part 9 1 516,
      .part 3 6 772, .part 6 3 772, .part 11 5 8961, .part 10 5 516, .part 6 3 772,
      .part 6 0 12306, .part 12 3 516, .part 12 3 516, .part 12 3 260, .part 12 3 516,
      .part 12 3 516, .part 10 5 516, .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516,
      .part 6 3 772, .part 11 5 8961, .part 10 5 516, .part 6 3 772, .part 6 0 12306,
      .part 12 3 516, .part 12 3 516, .part 12 3 260, .part 12 3 516, .part 12 3 516,
      .part 10 5 516, .part 9 1 516, .part 10 5 516, .part 9 1 516, .part 9 1 516, .part 12 3 516,
      .part 12 3 516, .part 3 6 772, .part 6 0 12306, .part 3 6 772, .part 6 0 12306,
      .part 12 3 516, .part 12 3 516, .part 3 6 772, .part 6 0 12306, .part 3 6 772,
      .part 6 0 12306, .part 9 1 516, .part 11 5 8961, .part 9 1 516, .part 11 5 8961,
      .part 6 0 12321, .part 6 0 12321, .part 9 1 516, .part 11 5 8961, .part 9 1 516,
      .part 11 5 8961, .part 6 0 12321, .part 6 0 12321]⟩,
  ⟨5, 231584178474632390853419071752762496470375758754488795703943343074919468499216,
    74256, 0, .between 2 4, [
      .part 9 3 576, .part 5 0 832, .part 12 3 576, .part 9 3 320, .part 10 5 832, .part 5 0 832,
      .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576,
      .part 12 3 576, .part 9 3 320, .part 10 5 832, .part 5 0 832, .part 9 3 320, .part 10 5 832,
      .part 5 0 832, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 10 5 832,
      .part 10 5 832, .part 6 3 832, .part 6 3 832, .part 6 3 832, .part 6 3 832, .part 6 0 12321,
      .part 10 5 832, .part 6 3 832, .part 6 3 832, .part 6 0 12321, .part 10 5 832]⟩,
  ⟨5, 2084257606271691517630554831891769022122695513404737819126338867586900368032016,
    74256, 0, .between 1 4, [
      .part 12 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 12 6 65, .part 9 3 576, .part 9 3 576, .part 12 6 65, .part 9 3 576, .part 9 3 576,
      .part 12 3 576, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 12 6 65, .part 9 3 576, .part 9 3 576, .part 6 0 12321, .part 6 0 12321, .part 6 3 832,
      .part 6 3 832]⟩,
  ⟨5, 29874359023227578419287591233976866906912936351029208205220498842819588947706128,
    74000, 0, .between 2 4, [
      .part 12 3 576, .part 9 3 576, .part 12 6 66, .part 5 0 832, .part 9 3 576, .part 9 3 576,
      .part 6 3 33, .part 12 6 66, .part 12 6 66, .part 6 3 33, .part 12 6 66, .part 12 6 66,
      .part 5 0 832, .part 9 3 576, .part 9 3 576, .part 5 0 832, .part 9 3 576, .part 9 3 576,
      .part 6 3 33, .part 12 6 66, .part 12 6 66]⟩,
  ⟨5, 474515981694521768845900607295104619955685605579989561763979845126598523025883408,
    70160, 0, .between 2 4, [
      .part 9 3 576, .part 10 5 832, .part 12 3 576, .part 9 3 320, .part 12 6 832, .part 10 5 832,
      .part 12 3 576, .part 5 0 832, .part 12 3 576, .part 12 3 576, .part 5 0 832, .part 12 3 576,
      .part 9 3 320, .part 12 6 832, .part 10 5 832, .part 9 3 320, .part 12 6 832, .part 10 5 832,
      .part 12 3 576, .part 5 0 832, .part 12 3 576]⟩,
  ⟨6, 34175792574734682735357695585254398690865867899390871966050482242630082646469800824960138185015568,
    1122832, 0, .between 2 4, [
      .part 9 3 576, .part 5 0 832, .part 12 3 576, .part 9 3 320, .part 10 5 832, .part 12 7 1344,
      .part 5 0 832, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576,
      .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 12 3 576, .part 9 3 320,
      .part 10 5 832, .part 12 7 1344, .part 5 0 832, .part 9 3 320, .part 10 5 832,
      .part 12 7 1344, .part 5 0 832, .part 12 3 576, .part 12 3 576, .part 12 3 576,
      .part 12 3 576, .part 10 5 832, .part 10 5 832, .part 6 3 832, .part 6 3 832, .part 6 3 832,
      .part 6 3 832, .part 6 3 832, .part 6 0 12321, .part 10 5 832, .part 10 5 832, .part 6 3 832,
      .part 6 3 832, .part 6 3 832, .part 6 0 12321, .part 10 5 832, .part 10 5 832]⟩,
  ⟨5, 2084257606271691929006694162193279560864991152742364064885863139707780528603408,
    70160, 0, .between 1 4, [
      .part 12 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 5 0 832, .part 9 3 576,
      .part 12 6 65, .part 12 4 832, .part 9 3 576, .part 12 6 65, .part 12 4 832, .part 9 3 576,
      .part 12 3 576, .part 5 0 832, .part 9 3 576, .part 12 3 576, .part 5 0 832, .part 9 3 576,
      .part 12 6 65, .part 12 4 832, .part 9 3 576]⟩,
  ⟨6, 139984046386112763159842226793134039074120474131997487700271441505750396686598528238286264296638775568,
    1122832, 0, .between 1 4, [
      .part 12 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 9 3 576, .part 12 6 65, .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 12 6 65,
      .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576,
      .part 9 3 576, .part 12 3 576, .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 12 6 65,
      .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 6 0 12321, .part 6 0 12321, .part 6 3 832,
      .part 6 3 832]⟩]

/-- The windows up to chunk 17 of the certificate for weight 5. -/
def known5_17 : List (List State) := known5_16 ++ [lines5_17.map Line.state]

/-- Chunk 17 of the certificate for weight 5 passes the check. -/
theorem check5_17 : chunkOK 5 parts known5_16 [] lines5_17 = true := by
  decide +kernel

/-- Lines 169 to 193 of the certificate for weight 5. -/
def lines5_18 : List Line := [
  ⟨5, 231584178474632390853419071752762496470375758754488794495017523460290293793040,
    139808, 0, .between 1 4, [
      .part 9 3 320, .earlier 17 6 274960 false, .earlier 17 7 274960 false,
      .earlier 17 8 274960 false, .earlier 17 9 274960 false, .earlier 17 10 5517840 false,
      .earlier 17 8 274720 false, .earlier 17 11 274960 false, .earlier 17 12 5517840 false,
      .earlier 17 8 274720 false, .earlier 17 11 274960 false, .earlier 17 12 5517840 false,
      .earlier 17 8 274960 false, .earlier 17 9 274960 false, .earlier 17 10 5517840 false,
      .earlier 17 8 274960 false, .earlier 17 9 274960 false, .earlier 17 10 5517840 false,
      .earlier 17 8 274720 false, .earlier 17 11 274960 false, .earlier 17 12 5517840 false,
      .part 9 3 576, .part 5 0 832, .part 9 3 576, .part 5 0 832, .part 12 3 576, .part 10 5 832,
      .part 9 3 320, .part 9 3 576, .part 9 3 576, .part 12 3 576, .part 10 5 832, .part 9 3 320,
      .part 9 3 576, .part 9 3 576, .part 9 3 576, .part 5 0 832, .part 9 3 576, .part 5 0 832,
      .small 0 1, .part 6 3 832, .part 12 3 576, .part 9 3 576, .part 9 3 576, .small 0 1,
      .part 6 3 832, .part 12 3 576, .part 9 3 576, .part 9 3 576, .part 6 0 12321,
      .part 6 0 12321, .part 5 0 832, .part 9 3 576, .part 9 3 576, .part 5 0 832, .part 5 0 832,
      .part 9 3 576, .part 9 3 576, .part 5 0 832, .part 6 3 832, .part 6 3 832, .part 5 0 832,
      .part 9 3 576, .part 9 3 576, .part 5 0 832, .part 5 0 832, .part 9 3 576, .part 9 3 576,
      .part 5 0 832, .part 6 3 832, .part 11 5 8961, .small 0 1, .part 6 3 832, .part 6 0 12306,
      .part 12 3 576, .part 12 3 576, .part 10 5 832, .part 12 3 576, .part 12 3 576,
      .part 9 3 320, .part 9 3 576, .part 9 3 320, .part 9 3 576, .part 9 3 576, .part 6 3 832,
      .part 11 5 8961, .small 0 1, .part 6 3 832, .part 6 0 12306, .part 12 3 576, .part 12 3 576,
      .part 10 5 832, .part 12 3 576, .part 12 3 576, .part 9 3 320, .part 9 3 576, .part 9 3 320,
      .part 9 3 576, .part 9 3 576, .part 10 5 832, .part 10 5 832, .part 5 0 832, .part 6 0 12306,
      .part 5 0 832, .part 6 0 12306, .part 10 5 832, .part 10 5 832, .part 5 0 832,
      .part 6 0 12306, .part 5 0 832, .part 6 0 12306, .part 10 5 832, .part 11 5 8961,
      .part 10 5 832, .part 11 5 8961, .part 6 0 12321, .part 6 0 12321, .part 10 5 832,
      .part 11 5 8961, .part 10 5 832, .part 11 5 8961, .part 6 0 12321, .part 6 0 12321]⟩,
  ⟨4, 6277101735386680763835789423207666416102355444464034513168,
    8736, 0, .neighbour, [
      .earlier 15 1 213520 false, .earlier 16 9 274960 false, .earlier 17 5 274960 false,
      .earlier 18 0 274960 false]⟩,
  ⟨4, 8464,
    8736, 0, .neighbour, [
      .earlier 16 1 213520 false, .earlier 17 5 213520 false]⟩,
  ⟨4, 12554203470773361527671578846415332832204710888928069026064,
    8736, 0, .neighbour, [
      .earlier 16 7 213520 false, .earlier 18 0 213520 false]⟩,
  ⟨3, 272,
    544, 0, .neighbour, [
      .earlier 16 8 12816 false, .earlier 18 1 12816 false, .earlier 18 2 12816 false,
      .earlier 18 3 12816 false]⟩,
  ⟨4, 340282366920938463463374607431768219664,
    8736, 0, .neighbour, [
      .earlier 17 5 205840 false, .earlier 18 0 201760 true]⟩,
  ⟨3, 340282366920938463463374607431768211472,
    544, 0, .neighbour, [
      .earlier 18 1 8976 false, .earlier 18 1 4896 true, .earlier 18 5 12816 false,
      .earlier 18 5 12576 true]⟩,
  ⟨4, 4722366482869645222416,
    8464, 0, .between 1 2, [
      .part 10 5 258, .part 12 2 18, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 9 1 258,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 12 2 18, .part 9 1 258, .part 9 1 258]⟩,
  ⟨4, 5444517870735015415413993718908291392016,
    8464, 0, .between 1 2, [
      .part 12 3 258, .part 9 1 258, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 12 4 33,
      .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 9 1 258, .part 12 4 33, .part 12 4 33]⟩,
  ⟨4, 100433627766186893615169205679486609008342445634816791552528,
    4368, 0, .between 1 2, [
      .part 10 5 258, .part 12 2 18, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 9 1 258,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 12 2 18, .part 9 1 258, .part 9 1 258]⟩,
  ⟨5, 1852673427797059126777135760139006547953064953180872166171761983257841225441808,
    74000, 0, .between 1 2, [
      .part 10 5 258, .part 12 2 18, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 12 2 18, .part 12 2 18, .part 12 2 18, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 9 1 258, .part 9 1 258, .part 9 1 258]⟩,
  ⟨5, 29642774844752946028434172162224104410442560592274719410725481319359298653921808,
    74000, 0, .between 1 2, [
      .part 12 3 258, .part 9 1 258, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 12 4 33,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 12 4 33, .part 12 4 33, .part 12 4 33]⟩,
  ⟨4, 8720,
    8736, 0, .between 1 2, [
      .part 9 1 258, .earlier 18 7 12816 false, .earlier 18 8 12816 false,
      .earlier 18 9 12816 false, .earlier 18 10 274960 false, .earlier 18 9 8976 false,
      .earlier 18 11 274960 false, .earlier 18 9 8976 false, .earlier 18 11 274960 false,
      .earlier 18 9 12816 false, .earlier 18 10 274960 false, .earlier 18 9 12816 false,
      .earlier 18 10 274960 false, .earlier 18 9 8976 false, .earlier 18 11 274960 false,
      .part 10 5 258, .part 10 5 258, .part 12 3 258, .part 9 1 258, .part 9 1 258, .part 12 3 258,
      .part 9 1 258, .part 9 1 258, .part 12 3 258, .part 12 3 258, .part 10 5 258, .part 9 1 258,
      .part 9 1 258, .part 10 5 258, .part 9 1 258, .part 9 1 258, .part 12 3 258, .part 12 3 258,
      .part 10 5 258, .part 10 5 258, .part 10 5 258, .part 12 3 258, .part 9 1 258, .part 9 1 258,
      .part 9 1 258, .part 10 5 258, .part 12 3 258, .part 9 1 258, .part 9 1 258, .part 9 1 258]⟩,
  ⟨4, 12554203470773361527671578846415332836927077371797714240016,
    8464, 0, .between 1 2, [
      .part 10 5 258, .part 12 2 18, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 9 1 258,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 12 2 18, .part 9 1 258, .part 9 1 258]⟩,
  ⟨4, 12554203470773361533116096717150348247618704607836360409616,
    8464, 0, .between 1 2, [
      .part 12 3 258, .part 9 1 258, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 12 4 33,
      .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 9 1 258, .part 12 4 33, .part 12 4 33]⟩,
  ⟨4, 112987831236960255142840784525901941840547156523744860570128,
    4368, 0, .between 1 2, [
      .part 10 5 258, .part 12 2 18, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 9 1 258,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 12 2 18, .part 9 1 258, .part 9 1 258]⟩,
  ⟨5, 1852673427797059126789689963609779909480736532027287499003966694146769294459408,
    74000, 0, .between 1 2, [
      .part 10 5 258, .part 12 2 18, .part 9 1 258, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 12 2 18, .part 12 2 18, .part 12 2 18, .part 12 2 18, .part 12 2 18, .part 12 2 18,
      .part 9 1 258, .part 9 1 258, .part 9 1 258]⟩,
  ⟨4, 1619492247729763637075078189058312950845379562116543519130128,
    4368, 0, .between 1 2, [
      .part 12 3 258, .part 9 1 258, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 12 4 33,
      .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 9 1 258, .part 12 4 33, .part 12 4 33]⟩,
  ⟨5, 29642774844752946028446726365694877771970232171121134743557686030248226722939408,
    74000, 0, .between 1 2, [
      .part 12 3 258, .part 9 1 258, .part 12 4 33, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 12 4 33, .part 12 4 33,
      .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258, .part 9 1 258,
      .part 12 4 33, .part 12 4 33, .part 12 4 33]⟩,
  ⟨4, 12554203470773361527671578846415332832204710888928069026320,
    8736, 0, .between 1 2, [
      .part 9 1 258, .earlier 18 13 12816 false, .earlier 18 14 12816 false,
      .earlier 18 15 12816 false, .earlier 18 16 274960 false, .earlier 18 17 12816 false,
      .earlier 18 18 274960 false, .earlier 18 17 12816 false, .earlier 18 18 274960 false,
      .earlier 18 15 12816 false, .earlier 18 16 274960 false, .earlier 18 15 12816 false,
      .earlier 18 16 274960 false, .earlier 18 17 12816 false, .earlier 18 18 274960 false,
      .part 10 5 258, .part 10 5 258, .part 12 3 258, .part 9 1 258, .part 9 1 258, .part 12 3 258,
      .part 9 1 258, .part 9 1 258, .part 12 3 258, .part 12 3 258, .part 10 5 258, .part 9 1 258,
      .part 9 1 258, .part 10 5 258, .part 9 1 258, .part 9 1 258, .part 12 3 258, .part 12 3 258,
      .part 10 5 258, .part 10 5 258, .part 10 5 258, .part 12 3 258, .part 9 1 258, .part 9 1 258,
      .part 9 1 258, .part 10 5 258, .part 12 3 258, .part 9 1 258, .part 9 1 258, .part 9 1 258]⟩,
  ⟨3, 528,
    544, 0, .neighbour, [
      .earlier 18 2 8976 false, .earlier 18 5 8976 false, .earlier 18 12 12816 false,
      .earlier 18 19 12816 false]⟩,
  ⟨4, 12554203470773361528352143580257209763853826586661250662416,
    8464, 0, .between 1 3, [
      .part 9 3 304, .small 0 1, .part 12 3 304, .part 9 3 288, .small 0 1, .part 12 5 288,
      .part 12 3 304, .part 12 5 288, .part 12 3 304, .part 9 3 288, .small 0 1, .part 9 3 288,
      .small 0 1, .part 12 5 288, .part 12 3 304]⟩,
  ⟨4, 12554203470773361533796661450992225174545453822699896832016,
    8464, 0, .between 1 2, [
      .part 12 3 288, .part 9 3 288, .part 12 6 33, .part 9 3 288, .part 9 3 288, .part 12 6 33,
      .part 12 6 33, .part 12 6 33, .part 12 6 33, .part 9 3 288, .part 9 3 288, .part 9 3 288,
      .part 9 3 288, .part 12 6 33, .part 12 6 33]⟩,
  ⟨4, 112987831236960255143521349259743818767473905738608396992528,
    4368, 0, .between 1 3, [
      .part 12 3 304, .part 12 2 560, .part 12 2 560, .part 9 3 288, .part 12 2 560,
      .part 12 5 288, .part 12 2 560, .part 12 5 288, .part 12 2 560, .part 9 3 288,
      .part 12 2 560, .part 9 3 288, .part 12 2 560, .part 12 5 288, .part 12 2 560]⟩,
  ⟨5, 1852673427797059126789689963609779909481417096761129375930893443361632830881808,
    74000, 0, .between 1 3, [
      .part 9 3 304, .small 0 1, .part 12 3 304, .part 9 3 288, .part 9 1 1056, .small 2 0,
      .part 12 5 288, .part 9 1 1056, .part 12 3 304, .part 12 5 288, .part 9 1 1056,
      .part 12 3 304, .part 9 3 288, .part 9 1 1056, .small 2 0, .part 9 3 288, .part 9 1 1056,
      .small 2 0, .part 12 5 288, .part 9 1 1056, .part 12 3 304]⟩]

/-- The windows up to chunk 18 of the certificate for weight 5. -/
def known5_18 : List (List State) := known5_17 ++ [lines5_18.map Line.state]

/-- Chunk 18 of the certificate for weight 5 passes the check. -/
theorem check5_18 : chunkOK 5 parts known5_17 [] lines5_18 = true := by
  decide +kernel

/-- Lines 194 to 201 of the certificate for weight 5. -/
def lines5_19 : List Line := [
  ⟨5, 29642774844752946028446726365694877771970912735854976620484612779463090259361808,
    74000, 0, .between 1 2, [
      .part 12 3 288, .part 9 3 288, .part 12 6 33, .part 9 3 288, .part 9 3 288, .part 9 3 288,
      .part 12 6 33, .part 12 6 33, .part 12 6 33, .part 12 6 33, .part 12 6 33, .part 12 6 33,
      .part 9 3 288, .part 9 3 288, .part 9 3 288, .part 9 3 288, .part 9 3 288, .part 9 3 288,
      .part 12 6 33, .part 12 6 33, .part 12 6 33]⟩,
  ⟨4, 12554203470773361528352143580257209759131460103791605448720,
    8736, 0, .between 1 2, [
      .part 9 3 288, .earlier 18 21 12816 false, .earlier 18 22 12816 false,
      .earlier 18 23 12816 false, .earlier 18 24 274960 false, .earlier 18 23 8976 false,
      .earlier 19 0 274960 false, .earlier 18 23 8976 false, .earlier 19 0 274960 false,
      .earlier 18 23 12816 false, .earlier 18 24 274960 false, .earlier 18 23 12816 false,
      .earlier 18 24 274960 false, .earlier 18 23 8976 false, .earlier 19 0 274960 false,
      .part 11 4 800, .part 11 4 800, .part 12 3 288, .part 9 3 288, .part 9 3 288, .part 12 3 288,
      .part 9 3 288, .part 9 3 288, .part 12 3 288, .part 12 3 288, .part 12 2 800, .part 9 3 288,
      .part 9 3 288, .part 12 2 800, .part 9 3 288, .part 9 3 288, .part 12 3 288, .part 12 3 288,
      .part 11 4 800, .part 11 4 800, .part 12 2 800, .part 12 3 288, .part 9 3 288, .part 9 3 288,
      .part 9 3 288, .part 12 2 800, .part 12 3 288, .part 9 3 288, .part 9 3 288, .part 9 3 288]⟩,
  ⟨3, 680564733841876926926749214863536422928,
    544, 0, .neighbour, [
      .earlier 18 3 8976 false, .earlier 18 5 8496 true, .earlier 18 19 8976 false,
      .earlier 19 1 12816 false]⟩,
  ⟨2, 16,
    32, 0, .neighbour, [
      .earlier 18 4 528 false, .earlier 18 6 528 false, .earlier 18 20 528 false,
      .earlier 19 2 528 false]⟩,
  ⟨3, 544,
    544, 0, .neighbour, [
      .earlier 18 12 8496 false, .earlier 19 1 8496 true]⟩,
  ⟨3, 680564733841876926926749214863536422944,
    544, 0, .neighbour, [
      .earlier 18 19 8496 false, .earlier 18 19 4656 true]⟩,
  ⟨2, 32,
    32, 0, .neighbour, [
      .earlier 18 20 288 false, .earlier 19 2 288 true, .earlier 19 4 528 false,
      .earlier 19 5 528 false]⟩,
  ⟨1, 0,
    0, 0, .neighbour, [
      .earlier 19 3 16 false, .earlier 19 3 16 true, .earlier 19 6 16 false, .earlier 19 6 16 true]⟩]

/-- The windows up to chunk 19 of the certificate for weight 5. -/
def known5_19 : List (List State) := known5_18 ++ [lines5_19.map Line.state]

/-- Chunk 19 of the certificate for weight 5 passes the check. -/
theorem check5_19 : chunkOK 5 parts known5_18 [] lines5_19 = true := by
  decide +kernel

end Cluster.Quiv.Certificate
